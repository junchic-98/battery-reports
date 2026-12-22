"""Offline tests. Run from the project folder:  python -m unittest discover tests"""
import json, sys, tempfile, unittest
from datetime import datetime, timedelta, timezone
from pathlib import Path
from unittest import mock

sys.path.insert(0, str(Path(__file__).resolve().parent.parent))
import feedparser
import run_daily as rd

NOW = datetime.now(timezone.utc)
RSS = '<rss version="2.0" xmlns:content="http://purl.org/rss/1.0/modules/content/"><channel>{}</channel></rss>'


def entry(xml):
    return feedparser.parse(RSS.format(f"<item>{xml}</item>")).entries[0]


def paper(title, **kw):
    kw.setdefault("journal", "Small"); kw.setdefault("url", "https://x.org/" + title.replace(" ", "-"))
    return rd.Paper(title=title, **kw)


class Parsing(unittest.TestCase):
    def test_wiley_abstract_comes_from_content(self):
        body = "We report a sulfide electrolyte. " * 5
        e = entry("<title>T</title><description>Small, EarlyView.</description>"
                  f"<content:encoded>Graphical text. ABSTRACT {body}</content:encoded>")
        self.assertEqual(rd._extract_abstract(e, "Small"), body.strip())

    def test_issue_line_is_not_an_abstract(self):
        for text in ("Small, EarlyView.", "Small, Volume 22, Issue 71, 18 December 2026."):
            self.assertIsNone(rd._extract_abstract(entry(f"<title>T</title><description>{text}</description>"), "Small"))

    def test_elsevier_authors_and_date(self):
        e = entry("<title>T</title><description>&lt;p&gt;Publication date: Available online 21 December 2026&lt;/p&gt;"
                  "&lt;p&gt;&lt;b&gt;Source:&lt;/b&gt; Joule&lt;/p&gt;&lt;p&gt;Author(s): Ann Lee, Bo Kim&lt;/p&gt;</description>")
        authors, date = rd._elsevier_meta(e)
        self.assertEqual(authors, ["Ann Lee", "Bo Kim"])
        self.assertEqual(date, datetime(2026, 12, 21, tzinfo=timezone.utc))
        self.assertIsNone(rd._extract_abstract(e, "Joule"))

    def test_title_keeps_only_formatting_tags(self):
        self.assertEqual(rd._clean_title('Li<sub class="x">2</sub>S\n <script>bad()</script>&lt;5'),
                         "Li<sub>2</sub>S bad()&lt;5")

    def test_crossref_formula_is_joined(self):
        self.assertEqual(rd._join_formulas("Li\n <sub>6</sub>\n PS\n <sub>5</sub>\n Cl solid"), "Li<sub>6</sub>PS<sub>5</sub>Cl solid")
        self.assertEqual(rd._join_formulas("CO<sub>2</sub> Reduction"), "CO<sub>2</sub> Reduction")


class Scoring(unittest.TestCase):
    def score(self, title):
        p = paper(title, journal="none"); rd.score_all([p]); return p.score

    def test_forms_that_used_to_score_zero(self):
        for t in ("Solid-State Batteries", "Solid Electrolytes", "Argyrodite\u2010Based Cells", "Li<sub>6</sub>PS<sub>5</sub>Cl"):
            self.assertGreater(self.score(t), 0, t)

    def test_unrelated_words_still_score_zero(self):
        for t in ("Perovskite solar cells", "Lithium-ion", "Seismic data"):
            self.assertEqual(self.score(t), 0, t)


class Rules(unittest.TestCase):
    def keep(self, p):
        return bool(rd.apply_custom_rules([p]))

    def test_ion_rule(self):
        self.assertFalse(self.keep(paper("<mark>Lithium</mark> \u2010 Ion cells")))
        self.assertTrue(self.keep(paper("Argyrodite cells", abstract="Unlike lithium-ion batteries, ...")))

    def test_top_journal_needs_battery_topic(self):
        self.assertFalse(self.keep(paper("Whale song", journal="Nature")))
        self.assertTrue(self.keep(paper("High ionic conductivity", journal="Nature")))
        for t in ("Polyimides for capacitive energy storage", "Shielding anode for seawater electrolysis"):
            self.assertFalse(self.keep(paper(t, journal="Nature Communications")), t)
        self.assertTrue(self.keep(paper("Electrolyte design for aqueous Zn-I2 batteries", journal="Nature Communications")))
        self.assertTrue(self.keep(paper("Ion transport in high-loading solid-state cathodes", journal="Nature Communications")))


class Dedup(unittest.TestCase):
    def run_dedup(self, old, new, days_ago):
        with tempfile.TemporaryDirectory() as d, mock.patch.object(rd, "OUT_DIR", Path(d)):
            name = (NOW - timedelta(days=days_ago)).strftime("%Y-%m-%d") + ".json"
            (Path(d) / name).write_text(json.dumps([old]), encoding="utf-8")
            return rd.deduplicate([new], max_age_days=14)

    def test_reported_long_ago_is_not_repeated(self):
        old = {"title": "<mark>Garnet</mark> Li<sub>7</sub> films", "url": "https://a.com/pii/S1?dgcid=rss", "doi": None}
        self.assertEqual(self.run_dedup(old, paper("Renamed completely", url="https://a.com/pii/S1"), 90), [])
        self.assertEqual(self.run_dedup(old, paper("Garnet Li<sub>7</sub> films"), 90), [])

    def test_similar_title_from_long_ago_is_a_new_paper(self):
        old = {"title": "Sulfide electrolytes for lithium batteries I", "url": "https://a.com/1", "doi": "10.1/a"}
        new = paper("Sulfide electrolytes for lithium batteries II", doi="10.1/b")
        self.assertEqual(len(self.run_dedup(old, new, 90)), 1)

    def test_old_paper_is_dropped(self):
        old = {"title": "x", "url": "https://a.com/1"}
        self.assertEqual(self.run_dedup(old, paper("Fresh title", published=NOW - timedelta(days=20)), 1), [])


class Fetching(unittest.TestCase):
    J = {"name": "J", "url": "https://j.org/rss", "issn": "1234-5678"}

    def test_falls_back_to_crossref(self):
        with mock.patch.object(rd, "_fetch_rss", side_effect=RuntimeError("HTTP 403")), \
             mock.patch.object(rd, "_fetch_crossref", return_value=[paper("A")]):
            _, papers, err = rd._fetch_single_journal(self.J)
        self.assertEqual((len(papers), err), (1, None))

    def test_failure_is_reported(self):
        with mock.patch.object(rd, "_fetch_rss", side_effect=RuntimeError("HTTP 403")), \
             mock.patch.object(rd, "_fetch_crossref", side_effect=RuntimeError("HTTP 500")):
            papers, failed = rd.fetch_all([self.J])
        self.assertEqual((papers, failed), ([], ["J"]))

    def test_block_page_counts_as_failure(self):
        page = mock.Mock(content=b"<!DOCTYPE html><html><body>Just a moment...</body></html>")
        with mock.patch.object(rd, "_get", return_value=page), self.assertRaises(RuntimeError):
            rd._fetch_feed("https://j.org/rss")

    def test_nothing_fetched_makes_the_run_fail(self):
        with mock.patch.object(rd, "fetch_all", return_value=([], ["J"])), self.assertRaises(SystemExit) as e:
            rd.main()
        self.assertEqual(e.exception.code, 1)


class Report(unittest.TestCase):
    def test_empty_report_names_failed_journals(self):
        with tempfile.TemporaryDirectory() as d, mock.patch.object(rd, "OUT_DIR", Path(d) / "out"):
            (Path(d) / "template.html").write_bytes(rd.TEMPLATE.read_bytes())
            with mock.patch.object(rd, "ROOT", Path(d)):
                page = rd.generate_report([], ["ACS Nano"]).read_text(encoding="utf-8")
        self.assertIn("Could not be fetched today: ACS Nano", page)
        self.assertIn("No relevant papers found today.", page)


if __name__ == "__main__":
    unittest.main()

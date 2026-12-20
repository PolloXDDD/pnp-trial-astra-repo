"""Check that successive drafts keep the earlier arguments in the same file.

For the present single-file LaTeX style, match every named result and proof
environment in sequence. Also require the body from Section 2 through the
last research section to be one unchanged substring. The introduction,
reading guide, final questions and appendix commentary may evolve.
"""
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parents[2]
EDITION = re.compile(r"-v([0-9]+)\.tex$")
RESULTS = re.compile(
    r"\\begin\{(theorem|proposition|corollary|lemma|proof|definition|example)\}"
    r".*?\\end\{\1\}", re.S)
START = r"\section{What the simulation measures}"
LIMITS = r"\section{Limits of the method and open questions}"


def compare(older, newer):
    old, new = older.read_text(), newer.read_text()
    body = old[old.index(START):old.index(LIMITS)].rstrip()
    assert body and body in new[new.index(START):new.index(LIMITS)], older
    results = list(RESULTS.finditer(old))
    proofs = sum(part[1] == "proof" for part in results)
    assert proofs and proofs == old.count(r"\begin{proof}"), older
    position = 0
    for part in results:
        position = new.index(part[0], position) + len(part[0])
    print(older.stem, "->", newer.stem, len(results),
          "earlier environments retained in order including", proofs, "proofs")


if __name__ == "__main__":
    catalog = {}
    for paper in (ROOT / "output/versions").glob("*.tex"):
        match = EDITION.search(paper.name)
        if match and int(match[1]) >= 18:
            v = int(match[1])
            assert v not in catalog, paper
            catalog[v] = paper
    assert 18 in catalog and 19 in catalog
    for v in range(19, max(catalog) + 1):
        compare(catalog[v - 1], catalog[v])

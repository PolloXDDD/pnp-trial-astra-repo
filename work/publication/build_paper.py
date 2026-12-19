"""Compile a continuation paper reproducibly from its single LaTeX source.

From a checkout, run python3 -B work/publication/build_paper.py duality-v19
with pdfLaTeX and PyMuPDF installed. Pass --check to compare with the
published copies without changing them. Build files stay out of the archive.
"""
from argparse import ArgumentParser
from pathlib import Path
import os
import re
import subprocess
import tempfile

import fitz

ROOT = Path(__file__).resolve().parents[2]
URL = "https://github.com/PolloXDDD/pnp-trial-astra-repo"


def compile_paper(stem, check=False):
    if not re.fullmatch(r"[a-z][a-z0-9-]*-v[1-9][0-9]*", stem):
        raise ValueError("Expected a paper stem such as duality-v19")
    src = ROOT / "work/tex" / (stem + ".tex")
    published = ROOT / "output/versions"
    env = dict(os.environ, SOURCE_DATE_EPOCH="1797724800", FORCE_SOURCE_DATE="1",
               TZ="UTC", LC_ALL="C")
    with tempfile.TemporaryDirectory(prefix="paper-", dir=ROOT.parent) as tmp:
        build = Path(tmp)
        code = src.read_bytes()
        (build / src.name).write_bytes(code)
        for _ in range(3):
            result = subprocess.run(
                ["pdflatex", "-no-shell-escape", "-interaction=nonstopmode",
                 "-halt-on-error", "-file-line-error", src.name],
                cwd=build, env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
            if result.returncode:
                raise RuntimeError(result.stdout.decode(errors="replace")[-3000:])
        log = (build / (stem + ".log")).read_text(errors="replace")
        problems = [s for s in log.splitlines() if re.search(
            r"(Overfull|LaTeX Warning:|pdfTeX warning|Package (?:hyperref|rerunfilecheck) Warning:|Missing character:)", s)]
        if problems:
            raise ValueError("\n".join(problems))
        pdf = build / (stem + ".pdf")
        with fitz.open(pdf) as doc:
            if len(doc) <= 91 or b"\\section{Introduction}" not in code or b"\\label{sec:three-prices}" not in code:
                raise ValueError("Expected the full cumulative manuscript")
            if URL not in {a.get("uri") for a in doc[0].get_links()}:
                raise ValueError("Missing first-page archive link")
            if any(not page.get_text().strip() or "??" in page.get_text() for page in doc):
                raise ValueError("Empty page or unresolved reference")
            print(stem, len(doc), "pages,", pdf.stat().st_size, "bytes")
        for path, data in ((published / src.name, code),
                           (published / pdf.name, pdf.read_bytes()),
                           (src.with_suffix(".pdf"), pdf.read_bytes())):
            if check:
                if path.read_bytes() != data:
                    raise ValueError(f"Rebuild differs at {path}")
            else:
                path.write_bytes(data)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("stem", nargs="+")
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    for paper in args.stem:
        compile_paper(paper, args.check)

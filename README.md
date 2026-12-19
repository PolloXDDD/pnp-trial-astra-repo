# Deterministic simulation under restricted certificate access

This repository preserves the research workspace for an English mathematical manuscript on upper bounds motivated by P versus NP. The principal results concern restricted verifiers. **The manuscript does not resolve P versus NP.** It is a research draft generated with OpenAI ChatGPT. It has not undergone independent peer review.

[Latest compiled checkpoint](output/versions/multiplicities-v16.pdf) · [Single-file LaTeX source](output/versions/multiplicities-v16.tex) · [All checkpoints](output/versions/)

## Where to start

* The binary part studies width-two oblivious programs, repeated private queries, ambiguity and the elimination of counting quantifiers. The characterization by affine sets of adjacent changes is checked in Lean.
* The unary part studies the number of states needed by a deterministic machine that must work on words of all lengths. This measures description size. Recognition of a given unary word is already possible in polynomial time.
* The paper identifies exactly where it uses an external result about the Riemann hypothesis. The finite prime-sum estimates do not need that result.

## Reproduction

A complete source is present alongside each PDF in [output/versions](output/versions/). Run pdfLaTeX three times on one of these `.tex` files in an empty build directory. No external bibliography is required.

[work/lean](work/lean/) contains the proof development. Use Lean 4.19.0 with its standard library and run `sh replay.sh` from that folder. [work/replay15](work/replay15/) preserves a separate clean build and its [axiom report](work/replay15/proof-log.txt), including the sharp completion criterion on an affine plane. [work/replay1](work/replay1/) contains the previous replay. The replay script selects the proof modules. Other `.lean` files and diagnostic logs are experimental material, including unsuccessful checks.

[work/tests](work/tests/) contains computational checks. The proofs distinguish formal results, ordinary mathematical arguments and finite experiments. The machine checks cover only the statements identified in the manuscript.

## Archive layout

The directory structure follows `/workspace`. Development notes, intermediate builds, old diagnostic logs, verification scripts and previews are retained so changes can be audited. Earlier drafts may be superseded. The reference material and the Lean distribution retain their original authorship and licensing. An archive inventory is maintained with the project.

The repository is at https://github.com/PolloXDDD/pnp-trial-astra-repo

All project papers contain a live first-page link to the repository. Each source fragment also includes the address. The [first revision](https://github.com/PolloXDDD/pnp-trial-astra-repo/tree/f59e6a69c54fe8e174e857559688b7acba0eff6e/output/versions) preserves the original twelve checkpoints before the addition of the footer. Third-party reference PDFs are kept intact.

The three largest Lean distribution files use Git LFS. The public copies of site responses omit cookies, temporary tokens and client identifiers. The [field counts by path](work/publication/redactions.tsv) record the omissions. Empty directories use a marker file. Git's own local administrative database is outside the archive.

The [manifest](MANIFEST.tsv) lists relative paths, public byte counts, SHA-256 checksums, Git object identifiers and storage types. It excludes its own row. After fetching the large files with Git LFS, run `python3 work/publication/verify_archive.py` from a clean checkout to compare those entries to the working tree. [Development notes](work/publication/DEVELOPMENT.md) track the questions addressed after version 12.

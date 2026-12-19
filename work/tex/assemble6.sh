#!/bin/bash
set -eu
cd /workspace/work/tex
bash build.sh "$1" preamble.tex start6.tex boundary6.tex prep_defs.tex definitions.tex exact.tex counter.tex dual.tex color.tex pack5.tex phase.tex sharing.tex sparse5.tex critical5.tex constant6.tex mixing.tex large.tex rh.tex sign.tex return.tex discuss6.tex cert.tex discrete.tex finiteapp.tex bib6.tex

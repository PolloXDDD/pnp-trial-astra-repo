from pathlib import Path as P
def patch(name,old,new):
    f=P(name+'.tex')
    s=f.read_text()
    assert old in s
    f.write_text(s.replace(old,new))
for f in ['preamble','start','discuss','bib']:
    P(f+'9.tex').write_text(P(f+'8.tex').read_text())
patch('start9','draft 8','draft 9')
patch('start9',r'''At width three, two visits to each private bit suffice to represent
all of $\NP$.''',r'''If at most $k$ certificates succeed on each input, at most $2k$
ever succeed over all inputs of a given length. With arbitrary mixed
affine queries this last bound fails, but we can eliminate any sequence
of threshold, exact-count and parity quantifiers in polynomial time
within the same width. At width three, two visits to each private bit
suffice to represent all of $\NP$.''')
patch('start9',r'''\subsection{Principal results}
Two scales''',r'''\subsection{Principal results}
For binary verification we study two different constraints on
simulation. If the original order of public queries is mandatory,
we precompute the effect of future private queries without knowing
the input (Theorem~\ref{thm:reset}). If we may change that order,
the number of \emph{different} successful certificates and the
structure of their fibers become useful. At width two a set of at
most $\lfloor\log_2 k\rfloor+2$ public inputs exposes all the useful
certificates. Both this bound and $2k$ are sharp
(Theorem~\ref{thm:support}). Linear matroid intersection controls the
loss when queries mix public and private bits (Theorem~\ref{thm:rank}).
Theorems~\ref{thm:threshold} and~\ref{thm:eliminate} give a different
polynomial simulation independent of that loss. They use the fact that
at most one subproblem survives each step of the elimination. The
equivalent formulation of $\Pclass$ versus $\NP$ in
Proposition~\ref{prop:NP} makes precise which restriction remains.

For unary automata two scales''')
patch('start9',r'''verification. Sections~\ref{sec:defs}''',r'''verification. Sections~\ref{sec:support} and~\ref{sec:threshold}
give the global support and counting theorems. Sections~\ref{sec:defs}''')
patch('start9','Using the released proof of that statement','Using the released proof of the classical hypothesis')
patch('start9','one additional pass.','''one additional pass. The appendices give quantitative estimates,
finite checks and the scope of the accompanying Lean formalization.''')
patch('discuss9',r'''untouched. Proposition~\ref{prop:NP}''',r'''untouched. An affine list has only one continuing branch at each
test, which is also the key to Theorem~\ref{thm:eliminate}. Already
the individual-bit disjunction of two independent parities can require
another state. At width three one can verify $y=x$ using individual
bit queries alone. Store each $x_i$ in one of two live states, reject
a disagreement at $y_i$ into a third absorbing state, and repeat.
Thus $k=1$ permits every private string to succeed somewhere.
Proposition~\ref{prop:NP}''')
patch('bib9',r'''\bibitem{BDVY}''',r'''\bibitem{Barrington}
D.~A.~Barrington.
Bounded-width polynomial-size branching programs recognize exactly
those languages in $\mathsf{NC}^1$.
\emph{Journal of Computer and System Sciences} 38 (1989), 150--164.
\href{https://doi.org/10.1016/0022-0000(89)90037-8}{doi:10.1016/0022-0000(89)90037-8}.

\bibitem{BDVY}''')
patch('bib9',r'''\bibitem{GT}''',r'''\bibitem{Edmonds}
J.~Edmonds.
Submodular functions, matroids, and certain polyhedra.
In \emph{Combinatorial Optimization --- Eureka, You Shrink!},
Springer, 2003, 11--26. Reprint of the 1970 article.
\href{https://doi.org/10.1007/3-540-36478-1_2}{doi:10.1007/3-540-36478-1\_2}.

\bibitem{GT}''')
s=P('assemble8.sh').read_text()
for f in ['preamble','start','discuss','bib']:
    s=s.replace(f+'8.tex',f+'9.tex')
s=s.replace('boundary6.tex ','boundary6.tex support.tex threshold.tex flags9.tex ').replace('finiteapp.tex ','finiteapp.tex checks9.tex ')
P('assemble9.sh').write_text(s)

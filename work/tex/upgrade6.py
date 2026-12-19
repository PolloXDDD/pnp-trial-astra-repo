from pathlib import Path
f=Path('boundary.tex').read_text()
f=f.replace('The following comparison makes the\nother important restriction, the treatment of certificates, precise.', 'We next isolate the role of private\naccess in a model that permits general binary public inputs.')
pos=f.index('\\begin{proposition}')
f=f[:pos]+Path('verifier.tex').read_text()+'\n'+f[pos:]
f=f.replace('The proposition is a normal\nform for the familiar verifier characterization, not a claim of priority.', 'Together with Theorem~\\ref{thm:reset}, this locates the change in the\nrepresentation of verification between widths two and three. It does\nnot imply a strict separation of the resulting language classes.')
Path('boundary6.tex').write_text(f)
f=Path('bib5.tex').read_text()
f=f.replace('\\bibitem{Chrobak}',r'''\bibitem{BDVY}
A.~Bogdanov, Z.~Dvir, E.~Verbin and A.~Yehudayoff.
Pseudorandomness for width-2 branching programs.
\emph{Theory of Computing} 9 (2013), 283--293.
\href{https://doi.org/10.4086/toc.2013.v009a007}{doi:10.4086/toc.2013.v009a007}.

\bibitem{BDFP}
A.~Borodin, D.~Dolev, F.~E.~Fich and W.~Paul.
Bounds for width two branching programs.
\emph{SIAM Journal on Computing} 15 (1986), 549--560.
\href{https://doi.org/10.1137/0215040}{doi:10.1137/0215040}.

\bibitem{Chrobak}''').replace('\\bibitem{MV}',r'''\bibitem{Makita}
T.~Makita, A.~Nagao, T.~Okada, K.~Seto and J.~Teruyama.
A satisfiability algorithm for deterministic width-2 branching programs.
\emph{IEICE Transactions on Fundamentals of Electronics, Communications
and Computer Sciences} E105-A (2022), 1298--1308.
\href{https://doi.org/10.1587/transfun.2021eap1120}{doi:10.1587/transfun.2021eap1120}.

\bibitem{MV}''')
f=f.replace('In \\emph{Proceedings of the Third Annual ACM Symposium on Theory of\nComputing}, 1971, 151--158.', 'In \\emph{Proc. STOC}, 1971, 151--158.')
Path('bib6.tex').write_text(f)
f=Path('discuss.tex').read_text()
f=f.replace('For instance, store a first\nbit, erase the state, and later check that same bit against a public\nbit. Treating the later query as fresh loses the constraint imposed by\nthe earlier check.', r'''For example, test $y=x_1$,
forget the value on success, and then test $y=x_2$, with absorbing
failure. Fresh choices would incorrectly accept $(x_1,x_2)=(0,1)$.
Theorem~\ref{thm:reset} integrates the later private queries into a
count vector, but its update rule can fail at width three.''')
Path('discuss6.tex').write_text(f)

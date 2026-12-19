from pathlib import Path as P
p=P('start11.tex').read_text().replace('draft 11','draft 12').replace(r'\ref{sec:boundary}--\ref{sec:classification}',r'\ref{sec:boundary}--\ref{sec:arity}').replace(r'\ref{sec:support}--\ref{sec:classification}',r'\ref{sec:support}--\ref{sec:arity}')
p=p.replace('For unary automata two scales',r'''The size of an individual parity test matters. Under unambiguity,
if each query contains at most $s\ge2$ bits, eliminating $m$ private
bits requires at most $s+(s-2)m$ per query. This is optimal when the
public dimension is sufficiently large. For a general counting
predicate, Theorem~\ref{thm:arity} gives the exact worst case even
when only an initial segment of the count table is specified.
Theorem~\ref{thm:parameter} allows a public-dependent predicate.

For unary automata two scales''')
P('start12.tex').write_text(p)
p=P('checks11.tex').read_text().replace('simulation, the global\nsupport estimates and the analytic results','simulation, the global\nsupport estimates, Section~\\ref{sec:arity} and the analytic results')
P('checks12.tex').write_text(p)
p=P('countcheck11.tex').read_text()+r'''
The arity tests used the following independent minimization. At a
proposed arity, search all admissible affine tests for a nonempty
proper exit on which the table is affine. If such an exit exists,
keep any one of them and repeat on the other half. This is exact
since a successful list remains correct under restriction, with its
original tests available on the smaller domain. If the table is
affine on the current domain, finish with an affine output. Among
three-bit functions we found two constants, $238$ further functions
of minimum arity one, and $16$ of minimum arity two. The construction
in the parity case of Theorem~\ref{thm:arity} gave the stated
minimum on all $210$ triples $1\le n\le7$, $0\le m\le5$,
$1\le s\le5$. We also tested the relative ternary condition against
affine hull intersection for all $131\,070$ pairs $(k,S)$ with
$1\le k\le16$ and $S\subseteq I_k$ on four index bits.
'''
P('countcheck12.tex').write_text(p)
p=P('discuss9.tex').read_text()
p=p.replace(r'''\begin{question}
For a fixed return''',r'''\begin{question}
For a parameter-dependent predicate with a partial count table and
nonaffine initial bit, what replaces the default-region condition
when there is no common separating count? The least change index
used in Theorem~\ref{thm:parameter} may exceed the promise bound on
an extension of the parameter set. Proposition~\ref{prop:separator}
handles a class of promises where this problem can be avoided.
\end{question}

\begin{question}
For a fixed return''')
P('discuss12.tex').write_text(p)
s=P('assemble11.sh').read_text().replace('classification11.tex','classification11.tex arity.tex parameters.tex').replace('start11.tex','start12.tex').replace('checks11.tex countcheck11.tex','checks12.tex countcheck12.tex').replace('discuss9.tex','discuss12.tex')
P('assemble12.sh').write_text(s)

from pathlib import Path as P
p=P('preamble9.tex').read_text()
p=p.replace(r'\begin{document}',r'''\setcounter{tocdepth}{1}
\setcounter{secnumdepth}{2}
\begin{document}''')
P('preamble10.tex').write_text(p)
s=P('start9.tex').read_text().replace('draft 9','draft 10').replace('Width bounds and the state complexity of unary automata','Counting quantifiers in width two and unary state complexity')
s=s[:s.index('We study')]+r'''We study upper bounds for deterministic simulation motivated by
$\Pclass$ versus $\NP$. A width-two oblivious program may reread
individual certificate bits in any order. We compute its number of
successful certificates, capped at $c$, in optimal width $2c+1$ while
preserving the public query schedule. If at most $k$ certificates
succeed per input, at most $2k$ ever succeed.

Allowing affine queries that mix public and private bits, we
characterize the predicates $q$ of the certificate count that always
preserve width two. The indices $i$ with $q(i)\ne q(i+1)$, written
in binary, must form an affine space or the empty set. This gives
polynomial-time elimination for arbitrary sequences of such
quantifiers. Four public bits suffice to witness every failure.
At width three, two visits to each private bit suffice to represent
all of $\NP$.

'''+s[s.index('Our main estimates'):]
s=s.replace('Our main estimates concern one-way unary automata. Let','For one-way unary automata let')
s=s.replace('The uniform polynomial\ntime question remains open.',r'These results leave $\Pclass$ versus $\NP$ open.')
i=s.index(r'\section{Introduction}')
s=s[:i]+r'''\medskip
\noindent\textbf{Reading guide.}
The binary results are in Sections~\ref{sec:boundary}--\ref{sec:classification}.
The unary estimates are summarized in Theorem~\ref{thm:summary}.
The role of the recent zeta-function result is specified at the
start of Section~\ref{sec:rh}. Section~\ref{sec:limits} separates
the remaining questions from the proved statements.
Appendix~\ref{app:checks} identifies the results checked in Lean.

\smallskip
\noindent\textbf{Keywords.}
Deterministic simulation, certificate complexity, branching programs,
counting quantifiers, unambiguous automata, Landau--Okhotin function.

\clearpage
\begingroup
\small
\tableofcontents
\endgroup
\clearpage

'''+s[i:]
s=s.replace(r'''Consider a unary verifier''',r'''The width-two case illustrates how strongly the representation of
a verifier can constrain its witnesses. For example, suppose there is
at most one successful certificate per input. Can a different private
string be needed at each public input? With separate bit queries, two
strings already cover all inputs that have a witness. If one can
compare a public bit with a private bit in a single query, there can
be exponentially many necessary strings. Yet we can count how many
inputs have a witness in either setting. The underlying statement
about counting quantifiers is Theorem~\ref{thm:classification}.

Consider a unary verifier''')
s=s.replace(r'''For unary automata two scales''',r'''The classification in Theorem~\ref{thm:classification} uses
\emph{adjacent changes} of a function of the count. For a predicate on
$\{0,\ldots,2^m\}$ one stores just its first value and equations for
the set of changes. The crucial operation removes one half of a
private fiber. Translation of the surviving interval need not be
linear in ordinary integer coordinates. The only translations needed
here have affine descriptions on the binary digits of the indices.
Conversely a missing fourth point of a plane of changes supplies an
explicit obstruction. No assumptions about complexity classes enter
either argument.

For unary automata two scales''')
s=s.replace(r'''Sections~\ref{sec:support} and~\ref{sec:threshold}''',r'''Sections~\ref{sec:support}--\ref{sec:classification}''')
P('start10.tex').write_text(s)
p=P('assemble9.sh').read_text().replace('preamble9.tex start9.tex','preamble10.tex start10.tex').replace('flags9.tex','flags9.tex classification.tex').replace('checks9.tex','checks9.tex countcheck.tex')
P('assemble10.sh').write_text(p)

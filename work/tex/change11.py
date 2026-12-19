from pathlib import Path as P
s=P('classification.tex').read_text().replace('of length $O(m+1)$ with just four public bits witnesses failure.','of length $3m+4$ with just four public bits witnesses failure.')
s=s.replace(r'''Compute $c+z_1z_2$ in the initial state, using individual bits.''',r'''Compute $c+z_1z_2$ in two layers, first storing $z_1$, then
updating the stored bit $s$ to $c+s z_2$.''').replace(r'''survives precisely where needed, and each toggle costs $O(1)$
ordinary bit queries.''',r'''survives precisely where needed. Each affine toggle on $u$ uses two
ordinary bit queries, absorbing the constant into the first update.
Including identity actions if needed gives exactly $2+m+2(m+1)=3m+4$
layers. We make no claim of minimality for this length.''')
s=s.replace(r'''For minimality, every Boolean function''',r'''There is also a common form for all these obstructions. Move the
missing point of the plane to $(1,1)$ by an affine choice of coordinates.
Then $D=1+u_1u_2$. Since $B+cD$ has odd weight, its difference from
$u_1u_2$ is affine. Up to this affine summand, \eqref{eq:badfunction}
is exactly $(u_1\land u_2)\lor(z_1\land z_2)$. This is the version
used in the formal proof.

For minimality of the public dimension, every Boolean function''')
P('classification11.tex').write_text(s)
s=P('checks9.tex').read_text()
s=s.replace('They address the positive simulation in Theorem~\\ref{thm:reset}.',r'''They address the positive simulation in Theorem~\ref{thm:reset}
and both directions of the classification in
Theorem~\ref{thm:classification}.''')
s=s.replace(r'''action at a layer may also be a function of that parameter. Time
bounds for tabulated vectors, the extremal constructions, the global
support estimates, the counting quantifiers and the unary results
are outside these checks.''',r'''action at a layer may also be a function of that parameter.

\paragraph{The counting theorem.}
The second group of files starts with affine maps defined by preservation
of $x+y+z$. The private cube is the function type
\texttt{Fin} $m\to\texttt{Bool}$. A family of affine equations is
encoded by repeated intersections with single affine tests. The
inconsistent system is allowed. The formalization proves the
following chain of statements.
\begin{enumerate}
\item \texttt{BooleanSpace}, \texttt{Fibers} and \texttt{Counts}
give the basic objects, elimination of a coordinate, parity integration
over a fiber and a normal form for the integer count of an actual list.
\item \texttt{Changes} and \texttt{Eliminate} prove the two half-interval
identities and the sufficiency theorem. The central lemma
\texttt{AffineCount.projection\_general} allows the entire predicate
to depend on the public argument under
\eqref{eq:initial-bit}--\eqref{eq:flat}.
\item \texttt{Closure}, \texttt{FourBits}, \texttt{Characterization}
and \texttt{Minimal} prove necessity. Twelve explicitly listed affine
planes suffice to refute all possible nonempty first exits for the
common four-bit obstruction. Lean checks this finite certificate by
reduction. The file \texttt{Minimal} proves that every function on three
bits has an affine list.
\item \texttt{Machines} proves equivalence with raw two-state programs
and transfers the characterization. For each layer the two possible
actions are arbitrary maps of a Boolean state. The last instruction
is stored first. The file \texttt{Literal} constructs a counterexample
with $3m+4$ individual queries. Thus
\texttt{AffineCount.sharp\_classification} tests preservation on exactly
this length and four public bits, while
\texttt{AffineCount.machine\_preservation} supplies the implication
for arbitrary public dimensions.
\end{enumerate}
We rebuilt the modules from source with warnings treated as errors.
The printed theorem dependencies use only the standard Lean principles
of propositional extensionality, classical choice and quotient soundness,
or subsets of these. The formal statements do not bound the run time
of the constructions. The sharpness arguments for the schedule-preserving
simulation, the global support estimates and the analytic results
are outside the preceding verification.''')
P('checks11.tex').write_text(s)
s=P('countcheck.tex').read_text()+r'''
For a further exhaustive check, construct one list for each of the
$50\,304$ functions on four bits in the mixed affine closure. Use
$m=1,2,3$ private bits in turn and every preserving predicate for each
choice. This gives $50\,304(8+24+104)=6\,841\,344$ pairs of lists
and predicates. On every public assignment the normalized result
agreed with direct counting. This checks the accompanying implementation
on the stated finite range. It is separate from the Lean proof.
'''
P('countcheck11.tex').write_text(s)
s=P('start10.tex').read_text().replace('draft 10','draft 11').replace(r'''Four public bits suffice to witness every failure.
At width''',r'''Four public bits suffice to witness every failure.
We give a Lean verification of this characterization.
At width''')
P('start11.tex').write_text(s)
s=P('assemble10.sh').read_text().replace('classification.tex','classification11.tex').replace('start10.tex','start11.tex').replace('checks9.tex countcheck.tex','checks11.tex countcheck11.tex')
P('assemble11.sh').write_text(s)

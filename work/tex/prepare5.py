from pathlib import Path
def get(n):return Path(n+'.tex').read_text()
def put(n,s): Path(n+'.tex').write_text(s)
s=get('sparse')
s=s.replace(r'''For each surviving index''',r'''For each surviving index''')
s=s.replace(r'''The grid and reciprocal interpolation''','''The grid and reciprocal interpolation''')
a=s.index(r'\paragraph{Verifying the period.}');b=s.index('The logarithm of this product is at least',a)
s=s[:a]+r'''\paragraph{Verifying the period.}
Refine each assigned class modulo $e$ to a single class modulo $qe$.
The least common multiple contains every item $q$. At each
$p\in\mathcal P$ it also contains one additional factor $p$ because
the denominator already contains $p$. Since all the underlying primes
are distinct, the product of their indicated powers divides the least
common multiple. By Corollary~\ref{lem:preserve} this suffices for
both $G(n,k)$ and $D(n,k)$, even if some classes must be deleted to
achieve the full period.

'''+s[b:]
put('sparse5',s)
s=get('critical')
a=s.index('All primes in the rounding denominators')
b=s.index(r'\paragraph{Value.}',a)
s=s[:a]+r'''By Corollary~\ref{lem:preserve}, every item contributes
its full power and every chosen $p$ contributes one more factor $p$
through its denominator.

'''+s[b:]
s=s.replace('with a base that is $B$ times a power of\ntwo between $D_0/(2\\lceil x^{1/3}\\rceil)$ and\n$D_0/\\lceil x^{1/3}\\rceil$','with a multiple of $B$ between\n$D_0/(2\\lceil x^{1/3}\\rceil)$ and $D_0/\\lceil x^{1/3}\\rceil$ as base')
put('critical5',s)
s=get('pack5').replace('Combine Lemmas~\\ref{lem:cycle} and~\\ref{lem:cut}','Combine Theorem~\\ref{lem:cycle} and Lemma~\\ref{lem:cut}')
put('pack5',s)
for name in ['phase','sparse5','critical5','sharing','return','rh','sign','constant','discrete','dual','color']:
 s=get(name)
 s=s.replace('Lemma~\\ref{lem:cycle}','Theorem~\\ref{lem:cycle}').replace('Lemma~\\ref{lem:preserve}','Corollary~\\ref{lem:preserve}')
 s=s.replace('the argument\nof Corollary~\\ref{lem:preserve} proves the desired period.',r'''the highest-digit
argument of Lemma~\ref{lem:irred} proves that the product of these
primes divides every eventual period.''')
 if name=='color':
  s=s.replace(r'M=(4h)^2',r'M=(8h)^2').replace(r'\ge h\lambda w_t(q)',r'\ge 2h\lambda w_t(q)')
 if name=='sharing':
  s=s.replace(r'Choose $M=(8h)^2$ in the definition of $U$ from the outset. Then for',r'By our choice $M=(8h)^2$ in the definition of $U$, for')
 if name=='phase':
  s=s.replace(r'''Theorem~\ref{thm:square} gives this latter coefficient for the actual
automata in the range
$n^{1/5}(\log n)^{-4/5}\ll k\ll M_n$ when both ratios tend to infinity
in the indicated directions. For fixed $k$ the high-incidence term in
\eqref{eq:high} is still on the scale of the proposed correction.''',r'''Theorem~\ref{thm:square} gives the latter coefficient for the actual
automata when $k/M_n\to0$ and $k/\kappa_n\to\infty$. For fixed $k$
the high-incidence term in \eqref{eq:high} has the same scale as this
correction. We next show that it changes the coefficient.''')
 if name=='critical5':
  s=s.replace(r'Write $\kappa_n=n^{1/5}(\log n)^{-4/5}$. Suppose that','Suppose that')
 if name=='constant':
  s=s.replace(r'$y=az^2/b$; outside',r'$y=az^2/b$. Outside')
 put(name,s)

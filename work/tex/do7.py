from pathlib import Path
r=lambda f:Path(f+'.tex').read_text()
w=lambda f,t:Path(f+'.tex').write_text(t)
s=r('return').splitlines(True)
pt1=''.join(s[:71])+''.join(s[71].split(' It suffices')[0])+'\n\n'
pt1=pt1.replace('Proof of the upper bounds in', 'Upper reductions for')
pt2=''.join(s[136:138]+s[158:]).replace('Proof of the remaining direction in','Lower estimates for parts 1 and 2 of')
pt2=pt2.replace('as above. Here','as in the fixed-$Q$ construction. Here')
pt2=pt2.replace('The extra losses are', 'The losses are')
pt1=pt1.replace('congruence of modulus', 'congruence of modulus')
w('return7',pt1+r('returnproj')+r('fixed')+pt2+r('returncritical'))
f=r('discuss6')
f=f.replace('the proof','the proof')
f=f.replace('The proof of Theorem~\\ref{thm:limit}\ndiscards all but one entry only for a bound that is sharp as $b$\ntends to zero.','The singleton restriction gives the correct leading behavior at both\nends by Theorems~\\ref{thm:limit} and~\\ref{thm:deficit}.')
f=f[:f.rindex('\\begin{question}')]+r'''\begin{question}
For a fixed return budget $r$ with several prime divisors, do the
outer coefficients in Theorem~\ref{thm:critreturn} always agree?
The prime power argument uses a multiple $a'$ of the part of $a$
coprime to $r$ in the interval $[a,a\chi_r(a)]$, itself coprime to $r$.
For $r=6$ and $a=2$, neither 2, 3 nor 4 is coprime to $r$.
The failure of this replacement leaves open whether a different
choice of the covering moduli recovers the same value.
\end{question}
'''
w('discuss7',f)
f=r('start6').replace('Research draft 6','Research draft 7')
f=f.replace('The continuous function $\\mathcal J$ has limits $0$ at zero and $1$ at\ninfinity.',r'''The continuous function $\mathcal J$ satisfies
$\mathcal J(b)\sim C_*\sqrt b$ at zero and
$1-\mathcal J(b)\sim 1/(4608b^2)$ at infinity.''')
w('start7',f)
f=r('constant6').replace('A solvable limit of the variational problem','Endpoint asymptotics of the variational problem').replace('The upper bound in \\eqref{eq:point-upper} below is strict for every','The right side of \\eqref{eq:point-upper} below is less than one for every')
w('constant7',f)

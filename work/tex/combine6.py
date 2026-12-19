from pathlib import Path
r=lambda f:Path(f+'.tex').read_text()
w=lambda f,t:Path(f+'.tex').write_text(t)
s=r('constant')
a=s.index('Let $\\Gamma(z)$')
b=s.index('\\subsection{An allocation')
s=s[:a]+r'''The upper bound in \eqref{eq:point-upper} below is strict for every
fixed $b>0$. On $0<z<1/2$ the gain is strictly less than one unless
$b/z^2$ is an integer, by \eqref{eq:local-cost}. This exceptional set
has measure zero.
The stronger assertion \eqref{eq:largeJ} is Theorem~\ref{thm:deficit}.
\end{proof}

'''+s[b:]
s=s.replace(r'1-O(1/b)&\le\mathcal J(b)\le1-\Omega(1/b^2)',r'\mathcal J(b)&=1-\frac1{4608b^2}+O(b^{-3})')
s=s.replace(r'\subsection{Continuity and the large-parameter limit}',r'\subsection{Continuity and strict bounds}')
s=s.replace(r'Proof of continuity and \eqref{eq:largeJ}',r'Proof of continuity and strict bounds')
s=s.replace(r'Completion of Theorem~\ref{thm:limit}',r'Proof of \eqref{eq:smallJ}')
s=s.replace('In one limit it reduces to a simpler allocation problem with\nan exact solution.', 'The two ends require different methods. The first is an\nallocation problem with an exact solution. The other uses a matching\nargument for reciprocal maps.')
w('constant6',s)
f=r('start5').replace('Research draft 5','Research draft 6')
f=f.replace('A weighted prime\nsum then gives', 'We evaluate its two endpoint asymptotics by a discrete allocation\nand a matching argument for reciprocal maps. A weighted prime sum gives')
f=f.replace('We give\na verifier comparison to identify the obstruction to extending this\nsimulation to the uniform time question', 'In a separate layered verifier model we give a sharp width bound\nfor projecting repeated private bits under commutation. With two states\nper layer this condition is automatic. Three states with two private\npasses can express polynomial verification. The uniform time question')
f=f.replace('versus $\\NP$,\nwhich remains open.', 'versus $\\NP$ remains open.')
f=f.replace(r'The continuous function $\mathcal J$ has limits $0$ at zero and $1$ at'+'\\n'+r'infinity.',r'''The continuous function $\mathcal J$ satisfies
$\mathcal J(b)\sim C_*\sqrt b$ as $b\downarrow0$ and
$1-\mathcal J(b)\sim 1/(4608b^2)$ as $b\to\infty$.''')
w('start6',f)

from pathlib import Path
import re
r=lambda f:Path(f+'.tex').read_text()
w=lambda f,t:Path(f+'.tex').write_text(t)
s=r('preamble').replace('pdftitle={Determinizing unary automata with bounded ambiguity}','pdftitle={Deterministic simulation under restricted certificate access}').replace('Determinizing unary automata with bounded ambiguity','Deterministic simulation under restricted certificate access')
w('preamble8',s)
f=r('start7')
s=r('front8')+'\n'+f[f.index('\\section{Introduction}'):]
s=s.replace('Consider a verifier that may make choices at every input letter but has',r'''A polynomial-time verifier may need the same certificate bit at
distant stages of a computation. How much does deterministic simulation
cost when this access is restricted? We separate two issues. In a
layered program we can hold the width fixed and vary the order of
private queries. In a unary automaton we can require fresh choices,
repeat a single transition rule and vary the number of successful
certificates. The first model concerns uniform verification on binary
inputs. The second measures memory over all input lengths.

Consider a unary verifier that may make choices at every letter but has''')
s=s.replace('large $n$ is equivalent to the Riemann hypothesis.',r'''large $n$ is equivalent to the classical Riemann hypothesis.
Using the released proof of that statement, the infimum of admissible
coefficients in place of $0.78$ belongs to $(0.77304021,0.773082)$.''')
s=s.replace(r'Part 3 is Theorem~\ref{thm:RH}.',r'Part 3 is proved in Theorems~\ref{thm:RH} and~\ref{thm:optimal}.')
s=s.replace('Sections~\\ref{sec:cycles}--','Sections~\\ref{sec:defs}--')
w('start8',s)
s=r('rh').replace('Put\n\\[\n S(y)=',r('recent')+'\nPut\n\\[\n S(y)=')
w('rh8',s)
f=r('discuss7')
f=f[:f.index('The estimates for')]+r'''The finite simulation and prime-sum estimates do not require any
assumption on the nontrivial zeros of $\zeta$. The numerical smooth
bound of Theorem~\ref{thm:optimal} uses the classical zero-location
theorem as an external input. None of these results decides
$\Pclass$ versus $\NP$. Three points delimit the argument.

'''+f[f.index('\\paragraph{Simultaneous'):]
w('discuss8',f)
b=r('bib6')+r('newbib')
ref=b[b.index('\\bibitem'):]
ref=ref.replace('\\end{thebibliography}','').replace('\\end{document}','')
refs=re.split(r'(?=\\bibitem)',ref)[1:]
refs.sort(key=lambda t:re.sub(r'[\s~\\{}.$"]','',t.split('\n')[1]).lower())
def k(t):
    key=t[t.index('{')+1:t.index('}')]
    return dict(AB='Arora',Alpoge='Alpoge',Banks='Banks',BR='Bajpai',BDVY='Bogdanov',BDFP='Borodin',DN='Deleglise',DGM='Dudek',GT='Gafni',GP='Geffert',LeanRH='Lean',OAI='OpenAI',MV='Montgomery').get(key,key)
refs.sort(key=k)
w('bib8',r'''\begin{thebibliography}{99}
\raggedright
'''+'\n\n'.join(v.strip() for v in refs)+r'''
\end{thebibliography}
\end{document}
''')

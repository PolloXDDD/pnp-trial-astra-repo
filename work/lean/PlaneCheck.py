from itertools import combinations
def core(x):return (x&3)==3 or (x>>2)==3
def point(x):return '('+','.join('('+','.join(str(bool(x>>j&1)).lower() for j in k)+')' for k in [(3,2),(1,0)])+')'
def triple(t):return '('+','.join(point(x) for x in t)+')'
def spans(t):
  return {i for i in range(1,32) if all((i&(x|16)).bit_count()%2 for x in t)}
cs={}
for a,b,c in combinations(range(16),3):
  d=a^b^c
  if d<c or core(a)^core(b)^core(c)^core(d)==0:continue
  t=(a,b,c)
  cs[t]=spans(t)
target=set(range(1,32))
best=[]
def exact(need,chosen):
   if not need:return chosen
   v=min(need,key=lambda i:sum(i in s and s<=need for s in cs.values()))
   for t,s in cs.items():
     if v not in s or not s<=need:continue
     ok=exact(need-s,chosen+[t])
     if ok:return ok
sol=exact(set(range(1,32))-{16},[]) or []
if not sol:
  while target:
    t=max(cs,key=lambda k: len(target&cs[k]))
    target-=cs[t]; sol.append(t)
print(len(sol))
open('triples.txt','w').write('[\n    '+',\n    '.join(triple(t) for t in sol)+']\n')
print(sol)

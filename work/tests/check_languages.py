"""Exhaustion of all length-unrestricted width-two Boolean functions on four variables.

An automaton state that depends on four bits is encoded as a 16-bit truth
table. Closure under all transition pairs removes any a priori length cut.
"""
from collections import Counter
from itertools import combinations

def parity(z):
    return z.bit_count()&1

def closure(d, forms):
    N = 1<<d
    one = (1<<N)-1
    masks=[sum(parity(f&x)<<x for x in range(N)) for f in forms]
    # At each answer the new state is zero, one, the old state, or its complement.
    found={0}
    queue=[0]
    for s in queue:
        for b in masks:
            for low in (0,one^b,s&(one^b),(one^s)&(one^b)):
                for high in (0,b,s&b,(one^s)&b):
                    q=low|high
                    if q not in found:
                        found.add(q)
                        queue.append(q)
    return found

def coverage(table,n,m):
    ny=1<<m
    sets=[(table>>(x*ny))&((1<<ny)-1) for x in range(1<<n)]
    k=max(t.bit_count() for t in sets)
    useful=0
    for s in sets:useful|=s
    if not useful:return k,0,0
    A=list(set(sets)-{0})
    for j in range(1,len(A)+1):
        for group in combinations(A,j):
            u=0
            for t in group:u|=t
            if u==useful:
                return k,useful.bit_count(),j
    raise AssertionError

def verify(n,m,forms,title,literal):
    d=n+m
    F=closure(d,forms)
    pure=closure(n,[1<<i for i in range(n)])
    stats=Counter()
    bounds={}
    for f in F:
        k,u,j=coverage(f,n,m)
        assert u<=2*k and (not k or j<=k.bit_length()+1),(n,m,f,k,u,j)
        if k<=1 and literal:
            projected=sum(int(bool((f>>(x*(1<<m)))&((1<<(1<<m))-1)))<<x for x in range(1<<n))
            assert projected in pure
        stats[k]+=1
        U,J=bounds.get(k,(0,0))
        bounds[k]=(max(U,u),max(J,j))
    print(title,n,m,len(F),dict(sorted(stats.items())),dict(sorted(bounds.items())))
    return F

def main():
    for n in range(1,4):
        m=4-n
        verify(n,m,[1<<i for i in range(4)],'single bits',True)
        verify(n,m,list(range(1,1<<m))+[a<<m for a in range(1,1<<n)],'separate affine',False)
    all_affine=closure(4,range(1,16))
    print('all mixed affine programs on four variables:',len(all_affine))
    equal=sum(1<<((i<<2)+i) for i in range(4))
    assert equal in all_affine and coverage(equal,2,2)==(1,4,4)
    print('two mixed equality tests have k = 1, support = cover number = 4')
if __name__=='__main__':
    main()

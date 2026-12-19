"""Small exact checks of the arithmetic period model, requiring the Python standard library."""
from itertools import combinations
from math import gcd,lcm
from collections import Counter
from fractions import Fraction as F

def irredundant(ms):
    L=lcm(*ms)
    return all(lcm(*ms[:i],*ms[i+1:])!=L for i in range(len(ms)))

def lists(n,ms=()):
    yield ms
    for x in range(ms[-1]+1 if ms else 2,n+1):
        if not irredundant(ms+(x,)): continue
        yield from lists(n-x,ms+(x,))

def residues(ms,rs=(),L=1):
    if len(ms)==len(rs):
        yield rs
        return
    m=ms[len(rs)]
    for r in range(gcd(m,L)):
        yield from residues(ms,rs+(r,),lcm(m,L))

def coverage(ms,rs):
    L=lcm(*ms)
    vals=[0]*L
    for m,r in zip(ms,rs):
        for i in range(r,L,m): vals[i]+=1
    return vals

def minimum_period(vals):
    word=bytes(map(bool,vals))
    return (word+word).find(word,1)

def max_crt(ms,rs):
    # Complete enumeration of the subfamilies of each small example.
    for k in range(len(ms),0,-1):
        for J in combinations(range(len(ms)),k):
            if all((rs[i]-rs[j])%gcd(ms[i],ms[j])==0 for i,j in combinations(J,2)):
                return k
    return 0

def check(n=60):
    caps=range(1,7)
    stats=Counter()
    best={k:[(1,(),()) for _ in range(n+1)] for k in caps}
    for ms in lists(n):
        stats['lists']+=1
        L=lcm(*ms)
        for rs in residues(ms):
            stats['placements']+=1
            vals=coverage(ms,rs)
            stats['points']+=L
            k=max(vals)
            assert minimum_period(vals)==L,(ms,rs)
            assert k==max_crt(ms,rs),(ms,rs,k)
            ds=tuple(gcd(m,lcm(*ms[:i],*ms[i+1:])) for i,m in enumerate(ms))
            assert sum(F(1,d) for d in ds)<=k
            stats['overlap '+str(k)]+=1
            for cap in caps:
                if cap>=k and L>best[cap][sum(ms)][0]:
                    best[cap][sum(ms)]=(L,ms,rs)
    for k in caps:
        for i in range(1,n+1):
            if best[k][i-1][0]>=best[k][i][0]: best[k][i]=best[k][i-1]
    return stats,best

if __name__=='__main__':
    import sys
    n=int(sys.argv[1]) if len(sys.argv)>1 else 60
    stats,best=check(n)
    print(stats)
    for i in (1,3,5,7,10,12,15,16,20,22,24,25,26,28,30,32,35,36,38,40,42,45,48,50,54,56,58,60):
        if i>n:continue
        print(i,[best[k][i][0] for k in best],[i+max(best[k][l][0]-l for l in range(i)) for k in best],best[1][i][1:],best[2][i][1:])

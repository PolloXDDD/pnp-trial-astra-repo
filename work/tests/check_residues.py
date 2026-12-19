"""Independent finite checks of the residue lemma and coprime comparison.

No data from the manuscript are used as optimal values. Cylinder constraints
and the proposed law are checked over rationals. SciPy is a separate
floating-point comparison, not a certificate.
"""
from fractions import Fraction as Q
from itertools import product,permutations
from math import prod,gcd
from functools import lru_cache
from scipy.optimize import linprog
import numpy as np

@lru_cache(None)
def pp(n):
    out={}
    p=2
    while p*p<=n:
        while n%p==0:
            out[p]=p*out.get(p,1)
            n//=p
        p+=1
    if n>1: out[n]=n
    return out

def ordered(r,u):
    return sorted(((Q(s-1,s*pp(r)[p]-1),s,pp(r)[p]) for p,s in pp(u).items()),reverse=True)

def mismatches(triples):
    saved=Q()
    pleft=Q(1)
    C=1
    extra=Q()
    for _,s,c in triples:
        C*=c
        partial=pleft*Q(s-1,s)
        saved+=partial/C
        extra+=partial*(1-Q(1,C))
        pleft/=s
    assert 1-saved==pleft+extra
    return 1-saved

def law(triples):
    cuts=sorted({Q(0),Q(1)} | {x[0] for x in triples})
    for lo,hi in zip(cuts,cuts[1:]):
        weights=[]
        for delta,s,c in triples:
            b=Q(1,s*c)
            weights.append(([b]+[(1-b)/(s-1)]*(s-1)) if hi<=delta
                           else [Q(1)]+[Q(0)]*(s-1))
        yield hi-lo,weights

def check_one(r,u,lp):
    triples=ordered(r,u)
    goal=mismatches(triples)
    # Each order gives an upper bound. The smallest is attained.
    assert min(mismatches(order) for order in permutations(triples))==goal
    assert goal>=max(Q(1,2),Q(1,u))
    regions=list(law(triples))
    assert sum(x for x,_ in regions)==1
    for _,weights in regions:
        assert all(sum(vec)==1 and min(vec)>=0 for vec in weights)
    patterns=list(product(*(range(-1,s) for _,s,_ in triples)))
    states=list(product(*(range(s) for _,s,_ in triples)))
    target=tuple(0 for _ in triples)
    inequalities=[]
    rhs=[]
    for spec in patterns:
        mass=sum(sz*prod(vec[i] for i,vec in zip(spec,weights) if i>=0)
                 for sz,weights in regions)
        need=prod(Q(1,s*c) for i,(_,s,c) in zip(spec,triples) if i>=0)
        assert mass>=need,(r,u,spec)
        if spec==target: assert mass==goal
        if lp:
            inequalities.append([-int(all(t<0 or t==v for t,v in zip(spec,x))) for x in states])
            rhs.append(-float(need))
    if lp:
        obj=np.zeros(u);obj[0]=-1
        res=linprog(obj,A_ub=inequalities,b_ub=rhs,A_eq=np.ones((1,u)),b_eq=[1],method='highs')
        assert res.success and abs(-res.fun-float(goal))<1e-9
    return len(patterns)

def check_digit_law(r,u,p):
    # Test all congruence cylinders in a larger period than the target u.
    # Compare both conditionals of the selected prime to their lower bounds.
    triples=ordered(r,u); regions=list(law(triples))
    assert p>2*u and gcd(r,p)==1
    M=u*r
    weights=[u*sum(sz*prod(vec[j%len(vec)] for vec in rows) for sz,rows in regions) for j in range(M)]
    assert sum(weights)==M
    count=0
    for v in (v for v in range(1,M+1) if M%v==0):
        charge=prod(pp(r)[q] for q in pp(v))
        for f in range(v):
            w=sum(weights[f::v])
            need=Q(1,charge*v*p)
            assert w/(M*p)>=need
            assert (Q(M//v)-w/p)/(M*(p-1))>=need
            count+=2
    return count

def sieve_test():
    failures=[]
    trials=0
    for r in range(1,10001):
        L=2
        while gcd(L,r)>1:L+=1
        test=all(L*(p-1)<=p*c*(p*c-1) for p,c in pp(r).items())
        # For a failure, u chi < 1 + L/2. Larger u never need a test.
        brute=True
        for u in range(2,2+L//4):
            if not pp(u).keys()<=pp(r).keys(): continue
            cost=u*prod(pp(r)[p] for p in pp(u))
            brute &= cost+L*mismatches(ordered(r,u))>=1+L
            trials+=1
        assert brute==test,(r,L)
        if not test: failures.append(r)
    assert failures[0]==2310
    return failures,trials

def main():
    count=specs=lpcount=0
    for r in range(1,121):
        for u in range(1,97):
            if pp(u).keys()<=pp(r).keys():
                lp=(u<=36 and r<=60)
                specs+=check_one(r,u,lp)
                lpcount+=int(lp);count+=1
    print('Exact cylinder checks',specs,'on',count,'supported cases, 1 <= r <= 120, 1 <= u <= 96')
    print('Floating point comparison with full residue LP on',lpcount,'cases')
    pairs=[(2,4),(6,6),(6,12),(12,18),(30,30),(60,30),(30,60),(210,210)]
    print('Exact projected class inequalities on extended periods',sum(check_digit_law(r,u,431) for r,u in pairs))
    print('D_6(6) =',mismatches(ordered(6,6)))
    failures,trials=sieve_test()
    print('Budgets <= 10000, direct envelope tests',trials,', exceptions',failures)
    print('All residue checks passed.')
if __name__=='__main__': main()

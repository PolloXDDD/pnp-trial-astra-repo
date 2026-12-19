"""Tests for the classification of count predicates. No external packages."""
from functools import lru_cache
from itertools import product
from collections import Counter
from random import Random

def parity(i):
    return i.bit_count() & 1

@lru_cache(None)
def hyperplanes(r):
    # Enumerate the two halves in corresponding affine coordinates on r-1 bits.
    result=[]
    for form in range(1,1<<r):
        pivot=1<<(form.bit_length()-1)
        left=tuple((z%pivot)+(z//pivot)*(2*pivot)+pivot*parity(form&((z%pivot)+(z//pivot)*(2*pivot))) for z in range(1<<(r-1)))
        right=tuple(a^pivot for a in left)
        result.append((left,right))
        result.append((right,left))
    return result

def affine(vals):
    # Table in binary order, |vals| a power of two.
    constant=vals[0]
    mask=sum((vals[1<<j]^constant)<<j for j in range(len(vals).bit_length()-1))
    return all((v^constant)==parity(mask&i) for i,v in enumerate(vals))

def affine_list(values):
    # Membership in the width-two affine class, via greedy affine exits.
    while not affine(values):
        for half,other in hyperplanes(len(values).bit_length()-1):
            if affine(tuple(values[i] for i in half)):
                values=tuple(values[i] for i in other)
                break
        else:
            return False
    return True

def obstruction(g, d, balanced):
    # Return the PUBLIC truth table of the result of applying g to the
    # explicit witness. The flag need only use single-bit primitive queries.
    r=len(g).bit_length()-1
    values=[]
    for key in range(1<<(d+6)):
        w1,a1,w2,a2,w0=[(key>>i)&1 for i in range(5)]
        u=key>>5
        if w1 or w2:
            c=(1<<(d-1)) if balanced else (a1 if w1 else a2)*(1<<d)
        elif w0:
            c=0
        else:
            c=(u>>1)+(u&1)
        values.extend(row[c] for row in g)
    assert len(values)==(1<<(d+r+6))
    return tuple(values)

def classify(g,check=False):
    """Rows in binary order. Each row has length 2^d+1."""
    r=len(g).bit_length()-1
    d=(len(g[0])-1).bit_length()-1
    if r:
        for half,other in hyperplanes(r):
            if all(len(set(g[i]))==1 for i in half) and affine(tuple(g[i][0] for i in half)):
                return classify(tuple(g[i] for i in other),check)
    end=affine(tuple(row[e] for row in g for e in (0,-1)))
    mid=d==0 or affine(tuple(row[1<<(d-1)] for row in g))
    if not (end and mid):
        if check:
            values=obstruction(g,d,end)
            assert not affine_list(values)
        return False
    if d==0: return True
    h=1<<(d-1)
    split=tuple(row[k:k+h+1] for row in g for k in (0,h))
    if not classify(split,check):return False
    if d>=2:
        center=tuple(row[h//2:h//2+h+1] for row in g)
        if not classify(center,check):return False
    return True

def counted(d,endcheck=False,verbose=False):
    M=(1<<d)+1
    cases=Counter()
    accepted=[]
    for q in product((0,1),repeat=M):
        ok=classify((q,))
        cases[ok]+=1
        if ok: accepted.append(q)
    print('m =',d,'all =',1<<M,'preserving =',cases[True],'failing =',cases[False],flush=True)
    if verbose:print(''.join(''.join(map(str,q))+' ' for q in accepted if not q[0]))
    if endcheck and cases[False]:
        rng=Random(73529)
        for i in range(10):
            while True:
                q=tuple(rng.randrange(2) for i in range(M))
                if not classify((q,)):break
            assert not classify((q,),True)
        print('  ten explicit terminal obstructions verified by direct testing of affine hyperplanes',flush=True)
    # Well-scoped predicates that are guaranteed to preserve the class.
    for t in range(M):
        for q in (tuple(int(i>=t) for i in range(M)),tuple(int(i==t) for i in range(M))):
            assert q in accepted
    assert tuple(i%2 for i in range(M)) in accepted
    return accepted

def main():
    for d in range(5):
        counted(d,True)
if __name__=='__main__':
    main()

"""Checks of the prefix completion lemma and the query arity constructions."""
from functools import lru_cache
from itertools import product

def parity(x):
    return x.bit_count()&1

def aff_hull(S):
    if not S:return set()
    a=min(S)
    V={0}
    for u in S:
        v=a^u
        if v not in V: V|={w^v for w in V}
    return {a^w for w in V}

def triples(S,k):
    # b and c taken in order; use distinct triples only.
    T=sorted(S)
    for i,a in enumerate(T):
        for j in range(i+1,len(T)):
            for b in T[j+1:]:
                t=a^T[j]^b
                if t<k and t not in S:return False
    return True

def check_completion():
    for m in range(5):
        tested=extended=0
        for k in range(1,(1<<m)+1):
            for mask in range(1<<k):
                S={i for i in range(k) if (mask>>i)&1}
                valid=not any(v<k and v not in S for v in aff_hull(S))
                assert valid==triples(S,k)
                tested+=1
                extended+=valid
        print('m =',m, 'partial change sets',tested, 'extendible',extended,flush=True)

@lru_cache(None)
def forms(n):
    return tuple(sum(parity(x&a)<<x for x in range(1<<n)) for a in range(1<<n))

def minimum_arity(table,n):
    cube=(1<<(1<<n))-1
    linear=forms(n)
    if table in (0,cube):return 0
    def affine(D):
        return any(((table^mask)&D) in (0,D) for mask in linear)
    for k in range(1,n+1):
        domain=cube
        while True:
            if affine(domain):return k
            for mask,f in enumerate(linear):
                if mask.bit_count()>k or (f&domain) in (0,domain):continue
                if affine(domain&f):
                    domain &= ~f
                    break
                if affine(domain&~f):
                    domain &= f
                    break
            else:break
    return None

def public_pair(n,h):
    if n==3 and h==2:
        return (lambda x:parity(x&3)), (lambda x:parity(x&6))
    if n>=4:
        return (lambda x:parity(x&((1<<h)-1))), (lambda x:((x>>1)&1)^int(x&12==12))
    return (lambda x:x&1),(lambda x:1)

def arity_examples():
    total=0
    for n,m,s in product(range(1,8),range(6),range(1,6)):
        worst=1 if n<=2 else (2 if n==3 else n)
        target=min(worst,s+max(0,s-2)*m)
        p,F=public_pair(n,target)
        h=2 if n==3 and target==2 else (1 if n<4 else target)
        if m and s>=2:
            remaining=h
            groups=[]
            j=0
            for cap in [s-1]+[s-2]*(m-1)+[s-1]:
                left=min(cap,remaining)
                groups.append(((1<<left)-1)<<j)
                j+=left
                remaining-=left
            assert remaining==0
        def verifier(x,y):
            if not F(x):return 0
            if not m or s==1:
                return p(x) and y==0
            for i,G in enumerate(groups):
                bit=parity(x&G)
                arity=G.bit_count()
                if i:bit^=(y>>(i-1))&1;arity+=1
                if i<m:bit^=(y>>i)&1;arity+=1
                assert arity<=s
                if bit!=(i==m):return 0
            return 1
        counts=[sum(verifier(x,y) for y in range(1<<m)) for x in range(1<<n)]
        assert counts==[p(x)*F(x) for x in range(1<<n)]
        t=sum(c<<x for x,c in enumerate(counts))
        ar=minimum_arity(t,n)
        assert ar==target,(n,m,s,target,ar)
        total+=1
    print('unique-certificate arity examples:',total,flush=True)
    total=0
    for n in range(1,8):
        h=1 if n<=2 else (2 if n==3 else n)
        p,F=public_pair(n,h)
        if n<=2:
            p,F=(lambda _:1),(lambda x:x&1)
        for c,b in product(range(2),repeat=2):
            table=sum((c^(b&p(x))^(p(x)&F(x)))<<x for x in range(1<<n))
            assert minimum_arity(table,n)==h
            total+=1
    print('mixed change patterns, affine output adjustments:',total,flush=True)
    n=3
    arities={}
    for table in range(256):
        k=minimum_arity(table,n)
        arities[k]=arities.get(k,0)+1
    assert max(arities)==2
    print('all three-variable Boolean functions, by least query arity:',arities,flush=True)
if __name__=='__main__':
    check_completion()
    arity_examples()

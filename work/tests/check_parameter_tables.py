"""Finite cross-checks of the parameter promise theorem."""
import numpy as np
from itertools import product,combinations
from functools import lru_cache
from random import Random
from parameter_tables import *
from check_languages import closure
from check_aggregators import classify,affine_list
from check_elimination import counts_for_list

def profiles():
    # Generate all attainable quadruples as Boolean tensors. A private split
    # is a shift of a full tensor. Public exits fill entire coordinate faces.
    previous=np.ones((2,)*4,dtype=bool)
    tested=direct=0
    for d in range(7):
        M=bit(d);H=M//2
        new=np.zeros((M+1,)*4,dtype=bool)
        if d:
            for i,j in combinations(range(4),2):
                for u,v in [(0,0),(0,M),(M,0),(M,M),(H,H)]:
                    idx=[slice(None)]*4;idx[i]=u;idx[j]=v;new[tuple(idx)]=True
            for shift in product([0,H],repeat=4):
                if sum(shift)%M==0:
                    new[tuple(slice(x,x+H+1) for x in shift)]|=previous
            if d>=2:
                new[(slice(H//2,H//2+H+1),)*4]|=previous
        else:new=previous
        if d<=2:
            # Independently compute all reachable Boolean transition tables.
            raw=closure(d+2,range(1,bit(d+2)))
            matrix=np.zeros_like(new)
            for f in raw:
                matrix[tuple(sum((f>>((y<<2)+x))&1 for y in range(M)) for x in range(4))]=True
            assert (matrix==new).all()
        strong=new.any(axis=-1);assert strong.all()
        opt=new.argmax(axis=-1)
        count=0
        # Every permutation of a four-point plane is affine.
        for a in range(M+1):
            for b in range(a,M+1):
                for c in range(b,M+1):
                    t=(a,b,c)
                    minimum,R=profile(d,t)
                    assert minimum==opt[t],(t,minimum,opt[t])
                    assert len(R)<=d+3
                    if d<=5 or count%101==0:
                        assert counts_for_list(R,2,d)==t+(minimum,)
                        direct+=1
                    count+=1
        tested+=count
        failed_caps=[]
        for k in range(1,M+1):
            limit=opt[:k+1,:k+1,:k+1].max()
            if limit>k: failed_caps.append(k)
            D=(k-1).bit_length()
            assert (limit<=k)==(k>=bit(D)-3)
            if D>=3:assert limit==bit(D)-3
        print('m =',d,'profiles',int(new.sum()),'ordered entries',new.size,
              'maximum least last count',int(opt.max()),'failing caps',failed_caps,flush=True)
        previous=new
    print('Sorted triples with repetition',tested,'constructive witnesses evaluated',direct)
    for m in (8,16,32,64,128,256):
        h=bit(m-2)
        t=(h-1,h+1,2*h+1)
        assert profile(m,t)[0]==bit(m)-3
        if m<=128:assert profile(m+7,t)[0]==bit(m)-3
    print('Large profiles checked through 256 private coordinates.')
    print('Least fourth count for 1,3,5 at m=3:',profile(3,(1,3,5))[0])
    print('Least fourth count for 3,5,9 at m=4:',profile(4,(3,5,9))[0])

def defaults():
    # One bit per truth table. For each flat S compute all tables having
    # default S via all chains to S, then test every independent point set.
    for d in range(1,5):
        N=bit(d)
        mask=bit(bit(N))-1
        all_points=tuple(range(N))
        coordinates=[mask//(bit(bit(i))+1)<<bit(i) for i in range(N)]
        @lru_cache(None)
        def choices(S):
            # Every affine table on S satisfies the parallelogram identities.
            valid=mask
            x=S[0]
            for y,z in combinations(S[1:],2):
                valid &= mask^(coordinates[x]^coordinates[y]^coordinates[z]^coordinates[x^y^z])
            return valid
        full=frozenset(range(N))
        allowed={full:mask}
        cubes={full}
        for _ in range(d):
            smaller=set()
            for U in cubes:
                for f in range(2,2*N):
                    H=frozenset(x for x in U if evaluate(f,x))
                    if H and H!=U:
                        C=U-H
                        allowed[C]=allowed.get(C,0)|(allowed[U]&choices(tuple(sorted(H))))
                        smaller.add(C)
            cubes=smaller
        terminal={D:G&choices(tuple(sorted(D))) for D,G in allowed.items()}
        empty=0
        for D,G in terminal.items():empty|=G
        assert empty.bit_count()==len(closure(d,range(1,N)))
        tested=0
        for l in range(4,d+2):
            for A in combinations(range(N),l):
                D=frozenset(hull(set(A)))
                if len(D)!=bit(l-1):continue
                small=mask
                for T in combinations(A,l-1):
                    small &= terminal[frozenset(hull(set(T)))]
                assert small & ~terminal[D]==0
                tested+=1
        print('p =',d,'truth tables',1<<N,'flats',len(terminal),
              'independent sets of size >=4',tested,'flags',empty.bit_count(),flush=True)
    # Three active points and a nonaffine baseline on two bits are minimal.
    a=(0,0,0,1)
    assert all(compatible(a,L) is not None for L in combinations(range(3),2))
    assert compatible(a,(0,1,2)) is None

def tests():
    rng=Random(514)
    # Compare against the earlier full-table recursive test.
    for m,d in [(0,2),(1,2),(2,1)]:
        size=bit(d)*(bit(m)+1)
        accepted=0
        for vals in product((0,1),repeat=size):
            Q=tuple(tuple(vals[p*(bit(m)+1):(p+1)*(bit(m)+1)]) for p in range(bit(d)))
            expected=classify(Q)
            assert expected==(decision(m,Q)[0]=='yes'),Q
            accepted+=expected
        print('Complete tables with (m,p) =',(m,d),'passed',accepted,'of',bit(size))
    # The exact gap example. Row 3 has no possible switch on the promise.
    for d in range(4,10):
        U=bit(d-2)
        values=[U-1,U+1,2*U+1,4*U-1]
        for k in range(2*U+1,4*U-1):
            Q=tuple(tuple(int(j==v)^int(p==3) for j in range(k+1)) for p,v in enumerate(values))
            status,w=decision(d,Q)
            assert (status=='yes')==(k<4*U-3),(d,k,status,w)
    print('Explicit cap separation family checked across 6 dyadic intervals.')
    total=0
    for case in range(600):
        m=rng.randint(1,5);d=rng.randint(1,3);n=rng.randint(0,3)
        # Select an affine joint flat and an individual attainable list.
        start=tuple(rng.randrange(2) for p in range(bit(d)))
        length=m+n+d
        source=normalize([(rng.randrange(2,bit(length+1)),rng.randrange(bit(length+1)))
                          for i in range(rng.randrange(1,length+1))]+[(1,rng.randrange(bit(length+1)))])
        counts=counts_for_list(source,n+d,m)
        k=max(1,max(counts))
        for attempt in range(20):
            E=[rng.randrange(2,bit(d+m+1)) for i in range(rng.randint(0,d+m+2))]
            Q=[]
            for p in range(bit(d)):
                row=[start[p]]
                for j in range(k):
                    row.append(row[-1]^int(all(evaluate(g,p+(j<<d))==0 for g in E)))
                Q.append(tuple(row))
            if decision(m,Q)[0]=='yes':break
        else:continue
        result=compile_on_promise(m,Q,n,source)
        assert len(result)<=d+n+1
        assert all(max(g,v)<bit(n+d+1) for g,v in result)
        actual=tuple(run(result,x) for x in range(len(counts)))
        answer=tuple(Q[x%bit(d)][c] for x,c in enumerate(counts))
        assert actual==answer,(Q,counts,source,result)
        total+=1
    print('Constructive parameter eliminations compared with truth tables',total)
    print('All tests passed.')
if __name__=='__main__':
    profiles()
    defaults()
    tests()

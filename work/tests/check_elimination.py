"""Independent tests of change sets, obstructions and symbolic elimination."""
from affine_elimination import *
from check_languages import closure
from check_aggregators import classify
from random import Random
from itertools import product
from collections import Counter
from functools import lru_cache
import sys

@lru_cache(None)
def predicate_list(d):
    for_d=[]
    for q in product((0,1),repeat=(1<<d)+1):
        eqs=equations_for_flat(changes(q),0,d)
        if eqs is not None:for_d.append((q,eqs))
    return for_d

def check_negative():
    all_four=closure(4,range(1,16))
    print('Four-bit affine closure:',len(all_four),flush=True)
    for d in range(5):
        yes=no=0
        checked={}
        for q in product((0,1),repeat=(1<<d)+1):
            E=equations_for_flat(changes(q),0,d)
            assert (E is not None)==classify((q,)),q
            if E is not None:
                yes+=1
                continue
            no+=1
            program,(a,b,c,off)=make_obstruction(q)
            # Check each distinct literal program against the raw transitions.
            key=tuple(program)
            if key not in checked:
                checked[key]=tuple(sum(raw_run(program,x+16*y) for y in range(1<<d)) for x in range(16))
            counts=checked[key]
            truth=0
            for x,count in enumerate(counts):
                A=(a,b,c,a^b^c)[x&3]
                assert count==A+(off^(int(x>=12)))
                truth |= q[count]<<x
            assert truth not in all_four,(q,truth)
        print('m =',d, 'preserve',yes, 'obstructions',no, 'distinct raw witnesses tested',len(checked),flush=True)

def shift_eq(eqs,n):
    return [((e>>1)<<(n+1))^(e&1) for e in eqs]

def counts_for_list(program,n,d):
    return tuple(sum(run(program,x+(y<<n)) for y in range(1<<d)) for x in range(1<<n))

def check_positives():
    rr=Random(741219)
    for m in range(5):
        total=0
        cases=0
        for q,eqs in predicate_list(m):
            for k in range(10):
                # k=0 the full dyadic contribution example. Other cases
                # stress affine subspaces and parity-balanced half blocks.
                n=m+1 if k==0 else rr.randint(1,6)
                mask=1<<(n+m+1)
                if k==0:
                    program=[(bit(n+j),bit(j+1)) for j in range(m,0,-1)]+[(1,2)]
                else:
                    program=[]
                    for i in range(rr.randrange(1,n+m+4)):
                        g=rr.randrange(2,mask)
                        v=rr.randrange(mask if (i+k)%4==0 else bit(n+1))
                        program.append((g,v))
                    program.append((1,rr.randrange(mask)))
                counts=counts_for_list(program,n,m)
                P=eliminate(program,n,m,q[0],shift_eq(eqs,n))
                assert len(P)<=n+1
                assert all(max(g,v)<bit(n+1) for g,v in P)
                for x,c in enumerate(counts):
                    assert run(P,x)==q[c],(n,m,program,q,x,P,c)
                total+=len(counts)
                cases+=1
        print('m =',m, 'preserving predicates',len(predicate_list(m)), 'lists tested',cases,'free inputs',total,flush=True)
    # Several blocks; relabeling public variables is unnecessary because
    # the blocks have already been placed in elimination order.
    for test in range(1000):
        ds=[rr.randint(1,3) for i in range(3)]
        n=rr.randrange(0,4)
        l=n+sum(ds)
        prog=[(rr.randrange(2,bit(l+1)),rr.randrange(bit(l+1))) for i in range(l)]+[(1,rr.randrange(bit(l+1)))]
        table=[run(prog,x) for x in range(bit(l))]
        for d in ds:
            l-=d
            q,eqs=rr.choice(predicate_list(d))
            table=[q[sum(table[x::bit(l)])] for x in range(bit(l))]
            prog=eliminate(prog,l,d,q[0],shift_eq(eqs,l))
            assert len(prog)<=l+1
            assert table==[run(prog,x) for x in range(bit(l))]
    print('1000 sequences of three quantifiers: every intermediate table agrees',flush=True)

def test_large():
    # Large problems where explicit count tables would be prohibitive.
    # Make the count range from 0 to 2^m by using m+1 independent bits.
    rr=Random(1253)
    for d in (16,64,256):
        n=d+1
        program=[(bit(n+j),bit(j+1)) for j in range(d,0,-1)]+[(1,2)]
        for _ in range(5):
            t=rr.randrange(1,bit(d)+1)
            E=[bit(n+1+j)^(((t-1)>>j)&1) for j in range(d)]
            proj=eliminate(program,n,d,0,E)
            assert len(proj)<=n+1
            xs=[0,1,2*t-2,2*t-1,min(2*t,bit(n)-1),bit(n)-1]+[rr.randrange(bit(n)) for i in range(300)]
            for x in xs:
                assert run(proj,x)==int((x>>1)+(x&1)>=t)
        print('m =',d, 'five succinct thresholds, including both sides of each cut',flush=True)

def exhaustive_flags(n=4):
    # Enumerate representatives via arbitrary affine resets + affine toggles.
    # At the outermost reset the exit can be any affine form. It is enough
    # to append a test taking precedence over all tests already present.
    forms=[sum(evaluate(g,x)<<x for x in range(bit(n))) for g in range(bit(n+1))]
    full=(1<<bit(n))-1
    indices={code: [(1,v)] for v,code in enumerate(forms)}
    queue=list(indices)
    for old in queue:
        for g in range(2,bit(n+1)):
            mask=forms[g]
            if (old & (full^mask))==old and old==0: pass
            keep=old & (full^mask)
            for v,value in enumerate(forms):
                candidate=keep|(mask&value)
                if candidate in indices:continue
                indices[candidate]=[(g,v)]+indices[old]
                queue.append(candidate)
    assert set(indices)==closure(n,range(1,1<<n))
    print('exhaustion using affine list representatives:',len(indices),flush=True)
    for d in (1,2,3):
        a=n-d
        pairs=0
        for truth,P in indices.items():
            counts=tuple(sum((truth>>(x+(y<<a)))&1 for y in range(1<<d)) for x in range(1<<a))
            for q,E in predicate_list(d):
                Q=eliminate(P,a,d,q[0],shift_eq(E,a))
                assert len(Q)<=a+1
                assert tuple(run(Q,x) for x in range(bit(a)))==tuple(q[c] for c in counts)
                pairs+=1
        print('exhaustive four variables, private',d,'pairs',pairs,flush=True)

if __name__=='__main__':
    if '--exhaustive' in sys.argv:exhaustive_flags()
    else:
        check_negative()
        check_positives()
        test_large()

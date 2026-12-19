"""Exact tests and reconstruction for promised parameter-dependent tables.

Rows of Q are indexed by public parameters. Row p lists q_p(0),...,q_p(k).
Bit masks, tests, variables and list outputs use affine_elimination.py.
"""
from functools import lru_cache
from itertools import product, combinations
from affine_elimination import evaluate, run, normalize, eliminate, bit

def hull(points):
    if not points:return set()
    first=min(points)
    out={first}
    for x in points:
        if x not in out:out.update([y^x^first for y in out])
    return out

def equations(points,d):
    # Construct a basis of equations for the affine hull with no cube expansion.
    if not points:return [1]
    x=next(iter(points))
    pivots={}
    for w in points:
        diff=w^x
        for p in sorted(pivots,reverse=True):
            if diff>>p&1:diff^=pivots[p]
        if diff:pivots[diff.bit_length()-1]=diff
    eqs=[]
    for j in range(d):
        if j in pivots:continue
        mask=bit(j)
        for p in sorted(pivots):
            if (mask&pivots[p]).bit_count()&1:mask^=bit(p)
        eqs.append(2*mask+((x&mask).bit_count()&1))
    return eqs

def compatible(a,required):
    """List for a with default hull(required), or None if impossible.
    A possible last unconditional exit models the empty default set."""
    N=len(a)
    assert N>0 and N&(N-1)==0
    target=hull(set(required))
    def output(domain):
        return next((v for v in range(2*N) if all(evaluate(v,x)==a[x] for x in domain)),None)
    result=[]
    domain=set(range(N))
    while domain:
        g=output(domain)
        if g is not None:
            for t in equations(target,N.bit_length()-1):
                if any(evaluate(t,x) for x in domain):
                    result.append((t,g))
                    domain={x for x in domain if not evaluate(t,x)}
            assert target==domain
            return result+[(1,g)]
        for t in range(2,2*N):
            U={x for x in domain if evaluate(t,x)}
            if U and U!=domain and not target&U:
                g=output(U)
                if g is not None:
                    result.append((t,g))
                    domain-=U
                    break
        else:return None
    raise AssertionError

@lru_cache(None)
def profile(m,t):
    """Least fourth count and a realizing list on two public inputs.
    Return a tuple to prevent editing cached lists. Public corners in order
    of their integer encoding are 00, 01, 10, 11.
    """
    assert len(t)==3 and min(t)>=0 and max(t)<=bit(m)
    M=bit(m)
    def interpolate(constraints):
        return next(a for a in range(8) if all(evaluate(a,x)==b for x,b in constraints))
    def two(left,right,l,r):
        # Make prescribed counts l,r on two distinct public corners.
        result=[]
        for j in range(m,0,-1):
            v=interpolate([(left,(min(l,M-1)>>(j-1))&1),
                           (right,(min(r,M-1)>>(j-1))&1)])
            result.append((bit(j+2),v))
        last=interpolate([(left,int(l==M)),(right,int(r==M))])
        return tuple(result+[(1,last)])
    if m==0:
        return 0,((interpolate([(0,1),(1,1),(2,0)]),interpolate([(0,t[0]),(1,t[1])])),
                   (1,interpolate([(2,t[2]),(3,0)])))
    H=M//2
    options=[]
    for i,j in combinations(range(4),2):
        pair={i,j}
        h=interpolate([(x,int(x in pair)) for x in range(4)])
        for z in (0,H):
            v=t+(z,)
            if v[i] in (0,M) and v[j] in (0,M):
                g=interpolate([(i,int(v[i]==M)),(j,int(v[j]==M))])
            elif v[i]==v[j]==H:g=bit(m+2)
            else:continue
            l,r=sorted(set(range(4))-pair)
            options.append((z,((h,g),)+two(l,r,v[l],v[r])))
    if options and min(options)[0]==0:return min(options)
    for g in range(8):
        u=tuple(t[i]-H*evaluate(g,i) for i in range(3))
        if min(u)<0 or max(u)>H:continue
        z,R=profile(m-1,u)
        options.append((z+H*evaluate(g,3),((bit(m+2),g),)+R))
    if H>=2 and min(t)>=H//2 and max(t)<=3*H//2:
        z,R=profile(m-1,tuple(x-H//2 for x in t))
        options.append((z+H//2,((bit(m+2),bit(m+1)),)+R))
    return min(options)

def validate(m,Q):
    N=len(Q); d=N.bit_length()-1
    k=len(Q[0])-1
    assert N==bit(d) and 1<=k<=bit(m)
    assert all(len(row)==k+1 and set(row)<={0,1} for row in Q)
    return d,k

def changes_equations(m,Q):
    d,k=validate(m,Q)
    changes={p+(i<<d) for p,row in enumerate(Q) for i in range(k) if row[i]!=row[i+1]}
    E=equations(changes,d+m)
    for p in range(bit(d)):
        for i in range(k):
            x=p+(i<<d)
            if (x in changes)!=all(not evaluate(e,x) for e in E):return None
    return E

def decision(m,Q):
    """Return status and, on a default-region failure, an activating tuple."""
    d,k=validate(m,Q)
    if changes_equations(m,Q) is None:return 'changes',None
    a=tuple(row[0] for row in Q)
    if compatible(a,()) is None:return 'baseline',()
    J={p:tuple(j for j in range(1,k+1) if row[j]!=a[p]) for p,row in enumerate(Q)}
    D=tuple(p for p in J if J[p])
    if compatible(a,D) is not None:return 'yes',None
    for size in (1,2,3):
        for P in combinations(D,size):
            if compatible(a,P) is not None:continue
            for t in product(*(J[p] for p in P)):
                if size<3 or profile(m,t)[0]<=k:
                    return 'activated',tuple(zip(P,t))
    return 'yes',None

def fiber_active(E,n_public,m,j):
    """Decide if an affine list has a public input of count j, via elimination.
    O(m) equations define the singleton or doubleton of switches for equality."""
    S=[i for i in (j-1,j) if 0<=i<bit(m)]
    eqs=[((w>>1)<<(n_public+1))^(w&1) for w in equations(S,m)]
    answers=eliminate(E,n_public,m,int(j==0),eqs)
    # A normalized list has nonempty exits until a forced final test.
    from affine_elimination import fibers
    def nonempty(rows):
        return 1 not in fibers(0,n_public,list(rows)).public
    restricted=[]
    for g,v in answers:
        if nonempty(restricted+[g^1,v^1]):return True
        restricted.append(g)
    return False

def compile_on_promise(m,Q,n,program):
    """Produce a width-two affine list for a preserving table and given program.
    From low to high, input bits are parameters, n other public bits, m private.
    Assumes N <= k. A failing row or a violated promise is not a specification.
    """
    d,k=validate(m,Q)
    E=changes_equations(m,Q)
    assert E is not None
    a=tuple(row[0] for row in Q)
    required=set()
    for p,row in enumerate(Q):
        def fix(w):
            return ((w>>(d+1))<<1)^evaluate(w,p)
        restricted=normalize([(fix(g),fix(v)) for g,v in program])
        if any(row[j]!=a[p] and fiber_active(restricted,n,m,j) for j in range(1,k+1)):
            required.add(p)
    L=compatible(a,required)
    assert L is not None
    if not required:return normalize(L)
    mask=bit(d+1)-1
    E=[(w&mask)|((w&~mask)<<n) for w in E]
    return normalize(L[:-1]+eliminate(program,n+d,m,L[-1][1],E))

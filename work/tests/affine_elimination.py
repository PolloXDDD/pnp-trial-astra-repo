"""Elimination in a width-two affine decision list, using integer bit masks.

A mask m denotes the affine form with constant m & 1. Variables are
stored in positions 1,2,... in the mask. Public variables occupy the
low n positions after the constant. The last d are private. For the
change set, private positions are the binary digits of the index, with
the most significant digit at n+d. Each equation has right side zero.
A program is a list of (test, value) pairs, ending with test 1.
The first true test returns its value.
"""
from dataclasses import dataclass

def bit(i):
    return 1 << i

def evaluate(mask, inputs):
    return (mask & (2*inputs+1)).bit_count() & 1

def run(program, inputs):
    for test, value in program:
        if evaluate(test, inputs):
            return evaluate(value, inputs)
    raise ValueError('missing default')

def normalize(program):
    # On a continuation, previous tests are zero. A reduced nonconstant
    # guard contributes a new independent equation.
    rows={}
    answer=[]
    for test, value in program:
        while test>1:
            i=test.bit_length()-1
            if i not in rows:
                rows[i]=test
                answer.append((test,value))
                break
            test ^= rows[i]
        if test==1:
            return answer+[(1,value)]
    raise ValueError('missing default')

def compose(form, n, private_forms):
    # Replace the block of high variables by the indicated affine forms.
    ans=form & (bit(n+1)-1)
    high=form>>(n+1)
    while high:
        low=high & -high
        ans ^= private_forms[low.bit_length()-1]
        high ^= low
    return ans

@dataclass
class Fiber:
    n: int
    dim: int
    public: list
    section: list

    def substitute(self, mask):
        return compose(mask,self.n,self.section)

    def sum_bit(self, mask):
        # Sum over the affine fiber in the two-element field.
        linear=self.substitute(mask)
        if self.dim==0: return linear
        if self.dim==1: return linear>>(self.n+1)
        return 0

def fibers(n, d, equations):
    # Row reduction on private coordinates. Each free coordinate becomes
    # a fresh variable in the section. The public projection is a list
    # of equations, possibly inconsistent.
    rows=list(equations)
    pivots={}
    for j in range(d):
        pivot=bit(n+1+j)
        i=next((k for k,row in enumerate(rows) if row & pivot),None)
        if i is None: continue
        r=rows.pop(i)
        for k,row in enumerate(rows):
            if row & pivot: rows[k]^=r
        for k in pivots:
            if pivots[k]&pivot: pivots[k]^=r
        pivots[j]=r^pivot
    section=[0]*d
    dim=0
    for j in range(d):
        if j not in pivots:
            dim+=1
            section[j]=bit(n+dim)
    for j,row in pivots.items():
        section[j]=compose(row,n,section)
    return Fiber(n,dim,rows,section)

def eliminate(program, n, d, initial, equations):
    """Return a normalized list for q(N_f) without iterating over bit strings.

    initial is q(0) and equations define the change set in d coordinates,
    with no public terms. Equation 1 denotes the inconsistent system.
    Generalization: initial and equations may already depend on x.
    """
    active=normalize(program)
    out=[]
    a=initial
    S=list(equations)
    while active:
        F=fibers(n,d,S)
        for g in F.public:
            if g==1: return normalize(out+[(1,a)])
            if g: out.append((g,a))
        test,value=active[0]
        active=active[1:]
        if not (test>>(n+1)):
            if value>>(n+1):
                leaf=a ^ F.sum_bit(1^bit(n+d))
            else:
                leaf=a ^ (value if F.dim==0 else 0)
            out.append((test,leaf))
            if test==1: return normalize(out)
            continue
        # Compute one private change of coordinates, substituting test=0
        # into the rest and test=1 into the exit.
        rest=fibers(n,d,[test])
        assert rest.dim==d-1 and not rest.public
        active=[(rest.substitute(g),rest.substitute(v)) for g,v in active]
        exit_value=fibers(n,d,[test^1]).substitute(value)
        top=bit(n+d)
        if exit_value>>(n+1):
            assert d>=2
            second=bit(n+d-1)
            # Off the interval, the excluded prefixes are 00 and 11.
            image=top^second^1
            before=top^1
            translation=[bit(n+1+j) for j in range(d-2)]+[1^second,second]
        else:
            image=top^exit_value
            before=exit_value
            translation=[bit(n+1+j) for j in range(d-1)]+[exit_value]
        g=F.substitute(image)
        if g>>(n+1):
            excluded=fibers(n,d,S+[image^1])
            a ^= excluded.sum_bit(before)
        elif g:
            out.append((g,a^F.sum_bit(before)))
            if g==1: return normalize(out)
        S=[compose(row,n,translation) for row in S]
        d-=1
    raise ValueError('missing default')

def equations_for_flat(S, n, d):
    """Small-test helper. Return equations for an explicit flat or None."""
    if not S:return [1]
    anchor=min(S)
    rows={}
    for v in S:
        z=v^anchor
        while z:
            j=z.bit_length()-1
            if j not in rows:
                rows[j]=z
                break
            z ^= rows[j]
    if len(S)!=bit(len(rows)): return None
    # Use the dual space, here deliberately enumerated only for the small
    # finite test tables. This is not part of the elimination algorithm.
    return [(w<<(n+1)) ^ ((w&anchor).bit_count()&1) for w in range(1,bit(d))
            if all((w&z).bit_count()%2==0 for z in rows.values())]

def changes(q):
    return tuple(i for i in range(len(q)-1) if q[i]!=q[i+1])

def make_obstruction(q):
    """The literal width-two construction for a non-preserving predicate.

    A returned step has (variable, f0, f1) where each action is a pair
    giving the new state for the two possible old states; variable -1
    selects the constant answer 0. Public bits 0,1 encode u and 2,3 encode z.
    """
    S=set(changes(q))
    if not S: return None
    a=min(S)
    pair=next(((b,c) for b in S for c in S if (a^b^c) not in S),None)
    if pair is None:return None
    b,c=pair
    off=1^(sum(q[t] for t in (a,b,c,a^b^c))&1)
    d=(len(q)-1).bit_length()-1
    identity=(0,1)
    zero=(0,0)
    neg=(1,0)
    one=(1,1)
    program=[(2,zero,one),(3,zero,identity)]
    if off: program.append((-1,neg,neg))
    forms=[0]+[(((a>>i)&1)+2*(((a^b)>>i)&1)+4*(((a^c)>>i)&1)) for i in range(d)]+[0]
    for i in range(d+1):
        if i:program.append((3+i,identity,zero))
        block=forms[i]^forms[i+1]
        if block&1:program.append((-1,neg,neg))
        if block&2:program.append((0,identity,neg))
        if block&4:program.append((1,identity,neg))
    return program,(a,b,c,off)

def raw_run(program,z):
    state=0
    for query,f0,f1 in program:
        f=f1 if query>=0 and ((z>>query)&1) else f0
        state=f[state]
    return state

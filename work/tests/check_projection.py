"""Exact checks of public-schedule projection, using only the Python standard library."""
from itertools import product
from random import Random
from collections import Counter

def reset(f):
    return all(i == f[0] for i in f)

def push(v, f):
    out = [0] * len(v)
    for i, t in enumerate(f):
        out[t] += v[i]
    return out

def add(a, b):
    return [x+y for x,y in zip(a,b)]

def preprocess(d, m, layers):
    # A layer is (private?, variable, map for 0, map for 1).
    def vector(cut, start, forced=None):
        v = [int(i == start) for i in range(d)]
        for j in range(m):
            u = [0] * d
            for bit in (0, 1):
                if forced and j == forced[0] and bit != forced[1]:
                    continue
                w = v.copy()
                for priv, k, f0, f1 in layers[cut+1:]:
                    if not priv or k != j:
                        continue
                    f = (f0, f1)[bit]
                    if reset(f):
                        break
                    w = push(w, f)
                else:
                    u = add(u, w)
            v = u
        return v

    initial = vector(-1, 0)
    data = []
    for i, (private, j, f0, f1) in enumerate(layers):
        if private:
            increments = [0] * d
            for bit, f in enumerate((f0,f1)):
                if reset(f):
                    increments = add(increments, vector(i, f[0], (j,bit)))
            data.append(increments)
        else:
            data.append([vector(i, f[0]) if reset(f) else None for f in (f0,f1)])
    return initial, data

def run(layers, pre, x, cap):
    v, data = pre
    trace = [[min(cap, w) for w in v]]
    for i, (private, j, f0, f1) in enumerate(layers):
        if private:
            v = add(trace[-1], data[i])
        else:
            r = data[i][x[j]]
            v = r if r is not None else push(trace[-1], (f0, f1)[x[j]])
        trace.append([min(cap, w) for w in v])
    return trace

def literal_trace(d, m, layers, x):
    # Independent direct evaluation of the defining intermediate-state invariant.
    trace = [[0]*d for _ in range(len(layers)+1)]
    for y in product(range(2), repeat=m):
        maps = [(f0, f1)[(y if priv else x)[j]] for priv, j, f0, f1 in layers]
        last = max((i for i,f in enumerate(maps) if layers[i][0] and reset(f)), default=-1)
        state = 0
        for k in range(len(layers)+1):
            if k > last:
                a = state
                for j in range(k, len(maps)):
                    if layers[j][0]:
                        a = maps[j][a]
                trace[k][a] += 1
            if k < len(layers):
                state = maps[k][state]
    return trace

def check_program(layers, d, m, nx, stats):
    data = preprocess(d,m,layers)
    for x in product(range(2), repeat=nx):
        direct = literal_trace(d,m,layers,x)
        for cap in (1, 2, 3, 1<<m):
            got = run(layers, data, x, cap)
            assert got == [[min(v,cap) for v in row] for row in direct]
        stats['public inputs'] += 1
        stats['complete evaluations'] += 1<<m
    stats['programs'] += 1

def main():
    stats=Counter()
    maps=list(product(range(2), repeat=2))
    # Exhaust all pairs of maps at each of four layers in the schedule y,x,y,z.
    for fs in product(maps, repeat=8):
        layers=[(bool(p),j,fs[2*i],fs[2*i+1]) for i,(p,j) in enumerate([(1,0),(0,0),(1,0),(1,1)])]
        check_program(layers,2,2,1,stats)
    print('width two, fixed four-layer schedule:', dict(stats))
    stats=Counter()
    rnd=Random(125017)
    for d in range(2,7):
        identity=tuple(range(d))
        resets=[(i,)*d for i in range(d)]
        rotations=[tuple((j+i)%d for i in range(d)) for j in range(d)]
        # Noninjective commuting powers of a saturating shift.
        shifts=[tuple(min(j+i,d-1) for j in range(d)) for i in range(d)]
        for case in range(180):
            private=(rotations,shifts,[identity])[case%3]+resets
            public=private if case%3!=2 else resets+[tuple(rnd.randrange(d) for _ in range(d)) for _ in range(6)]
            layers=[]
            for i in range(rnd.randint(4,22)):
                pr=rnd.randrange(5)<3
                pool=private if pr else public
                layers.append((pr,rnd.randrange(5 if pr else 3),rnd.choice(pool),rnd.choice(pool)))
            check_program(layers,d,5,3,stats)
    print('seeded commuting examples, widths 2 through 6:',dict(stats))
    for m in range(1,9):
        for c in range(1,(1<<m)//2+1):
            pairs={(min(j,c),min((1<<m)-j,c)) for j in range((1<<m)+1)}
            assert len(pairs)==2*c+1
    for d in range(2,7):
        supports={frozenset(row) for row in product(range(d),repeat=d)}
        assert len(supports)==(1<<d)-1
    print('sharpness constructions verified for the indicated small ranges')
if __name__=='__main__':
    main()

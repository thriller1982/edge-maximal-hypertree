"""Independent check of the threshold-on-endpoints weighted inequality."""
from fractions import Fraction
from itertools import combinations
from math import lcm
from random import Random
from stress import literal, simple, shadow
from wedge_budget import distances, root_component

def via_pairs(nei,d):
    deg={v:len(N) for v,N in nei.items()}
    q={v:(Fraction(1,deg[v]) if deg[v]>=d else 0) for v in nei}
    return {(a,b):(q[a]+q[b])*len(nei[a]&nei[b])/2
            for a,b in combinations(nei,2) if (q[a]+q[b]) and nei[a]&nei[b]}

def via_middle(nei,d):
    deg={v:len(U) for v,U in nei.items()}
    scale=lcm(*(i for i in deg.values() if i))
    total=0
    for x in nei:
        for a in nei[x]:
            if deg[a]>=d:
                for b in nei[x]-{a}:
                    total+=scale//deg[a]
    return Fraction(total,2*scale)

def check(n, G, d):
    N=distances(n,G)
    X=via_pairs(N,d)
    assert sum(X.values()) == via_middle(N,d)
    assert sum(X.values()) >= len(G) - n*d - Fraction(n,2)
    assert all(0<w<=1 for w in X.values())
    return X

def hypergraph(n, H, d):
    T=shadow(H)
    G=set(combinations(range(n),2))-T
    X=check(n,G,d)
    Tcomp={p:root_component(H,p) for p in T}
    assert set(X)<=T
    assert all(len(Tcomp[p])>=3 and d*w<=len(Tcomp[p])+2 for p,w in X.items())
    s=sum(len(C)>=2 for C in Tcomp.values())
    # Exact rational comparison, including the final finite inequality.
    assert 3*s+len(T)+sum(X.values()) <= (10+Fraction(20,d))*len(H)
    assert 5*d*n*n <= (40*d+80)*len(H)+4*n*d*d+16*n
    return bool(X)

if __name__=='__main__':
    checked=0
    for n in range(1,6):
        E=list(combinations(range(n),2))
        for mask in range(1<<len(E)):
            G={e for i,e in enumerate(E) if mask>>i&1}
            for d in range(1,n+1):
                check(n,G,d)
                checked+=1
    print(f'{checked} exhaustive (simple graph, threshold) inputs',flush=True)
    R=Random(7243)
    for n in (24,25,49,100):
        for p in (0.2,0.5,0.8):
            for _ in range(6):
                G={e for e in combinations(range(n),2) if R.random()<p}
                for d in (1,24,25,50):
                    check(n,G,d)
    print('288 random dense (simple graph, threshold) inputs',flush=True)
    count=0
    for n in (6,7,8,9):
        opts=list(combinations(range(n),3))
        for _ in range(12):
            R.shuffle(opts)
            H=set()
            for e in opts:
                if not simple(n,H|{e}):
                    H.add(e)
            for d in (1,2,3,24):
                count+=hypergraph(n,H,d)
    assert count>0
    print(f'192 maximal hypergraph/threshold inputs, {count} nonzero',flush=True)
    # Negative control: directed adjacency breaks the middle-vs-endpoints count.
    bad={0:{1},1:{2},2:{0,1},3:{2}}
    assert sum(via_pairs(bad,1).values())!=via_middle(bad,1)
    # A hypergraph not satisfying saturation may put positive wedge weights
    # on absent shadow pairs, so the support restriction cannot be dropped.
    H={(0,1,2)}
    T=shadow(H)
    G=set(combinations(range(5),2))-T
    assert set(check(5,G,1))-T and not literal(5,H|{(2,3,4)})
    print('negative controls passed',flush=True)

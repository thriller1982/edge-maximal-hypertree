"""Probe the linear error argument with exact rational weights."""
from fractions import Fraction as F
from itertools import combinations
from random import Random
from stress import literal, simple, shadow
from wedge_budget import distances, root_component

def graph_energy(n,G,d):
    N=distances(n,G)
    deg={a:len(U) for a,U in N.items()}
    q={a:F(1,deg[a]) if deg[a]>=d else F(0) for a in N}
    X={}
    P={}
    for a,b in combinations(N,2):
        c=len(N[a]&N[b])
        if c and (q[a] or q[b]):
            X[a,b]=c*(q[a]+q[b])/2
            P[a,b]=c*q[a]*q[b]
    gam=sum(q[a]*deg[b]+q[b]*deg[a]-2 for a,b in G if q[a] and q[b])
    r={a:sum(q[b] for b in N[a]) for a in N}
    var=sum(max(0,u-1)**2 for u in r.values())
    assert sum(r.values())<=n and var<=2*gam/d
    assert sum(P.values())<=sum(u*u for u in r.values())/2
    E=sum(deg[x]*sum(q[a]*q[a] for a in N[x]) for x in N)
    assert sum(u*u for u in r.values())<=E<=n+2*gam/d
    W=sum(X.values())
    Z=sum(P.values())
    assert W>=len(G)-n*(d-1)-F(n,2)+gam/2
    if d>=5: assert W-F(5,2)*Z>=len(G)-(F(d)+F(3,4))*n
    return X,P

def check_h(n,H,d):
    T=shadow(H)
    G=set(combinations(range(n),2))-T
    X,P=graph_energy(n,G,d)
    assert set(X)<=T
    adj=distances(n,G)
    for a,b in combinations(range(n),2):
        codeg=len(adj[a]&adj[b])
        if codeg:
            assert (a,b) in T and codeg<=len(root_component(H,(a,b)))-2
    covers={p:root_component(H,p) for p in T}
    S=0
    for C in set(covers.values()):
        Csh=shadow(C)
        t=len(C)
        S+=len(Csh) if t>1 else 0
        w=sum(X.get(p,0) for p in Csh)
        f=sum(P.get(p,0) for p in Csh)
        assert 2*w<=len(Csh)+max(0,t-2)*f
        assert (4 if t>1 else 1)*len(Csh)+w<=10*t+F(5,2)*f
    assert n<4 or s>=n*(n-1)//2-n*n//4
    assert 40*len(H)+31*n>=5*n*n
    return bool(X)

if __name__=='__main__':
    tests=0
    for n in range(1,6):
        E=list(combinations(range(n),2))
        for m in range(1<<len(E)):
            G={e for i,e in enumerate(E) if m>>i&1}
            for d in range(1,n+1):
                graph_energy(n,G,d)
                tests+=1
    print(f'{tests} exhaustive graph energy tests (each threshold)',flush=True)
    R=Random(483372)
    for n in (49,65,96,120):
        for p in (0.15,0.36,0.63,0.9):
            for _ in range(5):
                G={e for e in combinations(range(n),2) if R.random()<p}
                for d in (1,3,5,24):
                    graph_energy(n,G,d)
    print('320 randomized graph tests; includes dense unbalanced-degree instances',flush=True)
    for t in range(3,200):
        if t<=4:
            assert (4+F(t-2,5))*(2*t+1)<=10*t
        else:
            for k in range(1,501):
                e=F(k,100)
                assert F(5,2)*(2*e+2*t-9)>=(t-2)*e
    # Exact synthetic high-weight component budgets where the old slack
    # allows a positive excess. Charging coefficient 2 fails on these.
    for t in (100,500):
        s=2*t+1
        c=t-2
        w=F(s)
        f=F(s,c)
        assert 4*s+w<=10*t+F(5,2)*f
        assert 4*s+w>10*t+2*f
    R=Random(81110)
    for n in (6,7,8,9):
        E=list(combinations(range(n),3))
        for _ in range(12):
            R.shuffle(E)
            H=set()
            for e in E:
                if not simple(n,H|{e}): H.add(e)
            check_h(n,H,5)
    print('48 maximal hypergraph checks, local synthetic boundary tests, and negative coefficient control passed',flush=True)
    print('finite local arithmetic and random surplus checks passed',flush=True)
    # The variance charge is needed: a star can make F quadratic at d=1.
    N=80
    G={(0,v) for v in range(1,N)}
    _,P=graph_energy(N,G,1)
    assert sum(P.values())>N
    print('degree-imbalance negative control passed',flush=True)

"""Wedge locality / weighted budget, exact arithmetic; no third-party packages."""
from fractions import Fraction
from itertools import combinations
from random import Random
from stress import literal, simple, pair, shadow

nonvacuous = 0

def root_component(H, ab):
    a,b=ab
    queue=[e for e in H if a in e and b in e]
    assert queue
    seen=set(queue)
    for e in queue:
        for f in H-seen:
            if sum(x in f for x in e)==2:
                queue.append(f)
                seen.add(f)
    return frozenset(seen)

def distances(n,G):
    return {v:{w for w in range(n) if w!=v and pair(v,w) in G} for v in range(n)}

def audit(n,H,d=24):
    global nonvacuous
    T=shadow(H)
    G=set(combinations(range(n),2))-T
    adj=distances(n,G)
    c={ab:root_component(H,ab) for ab in T}
    for x in range(n):
        for a,b in combinations(sorted(adj[x]),2):
            h=tuple(sorted((x,a,b)))
            if literal(n,H|{h}):
                assert (a,b) in c
                C=c[a,b]
                assert len(C)>=3 and any(x in e for e in C), (H,h,C)
    if any(not simple(n,H|{e}) for e in combinations(range(n),3) if e not in H):
        return False
    assert all(pair(a,b) not in G for x in adj for a,b in combinations(adj[x],2))
    U=set(range(n))
    while (small:={v for v in U if len(adj[v]&U)<d}):
        U.remove(min(small))
    nei={v:adj[v]&U for v in U}
    g=sum(map(len,nei.values()))//2
    assert g>=len(G)-n*d
    wt={}
    for a,b in combinations(sorted(U),2):
        j=len(nei[a]&nei[b])
        if j:
            wt[a,b]=j*(Fraction(1,2*len(nei[a]))+Fraction(1,2*len(nei[b])))
            assert wt[a,b]<=1
            assert d*wt[a,b]<=len(c[a,b])+2
    nonvacuous += bool(wt)
    W=sum(wt.values())
    hop=sum((Fraction(sum(len(nei[w])-1 for w in nei[v]),2*len(nei[v])) for v in U), Fraction(0))
    assert W==hop and 2*W>=2*g-len(U)
    for C in set(c.values()):
        t=len(C)
        s=len(shadow(C))
        a=sum(wt.get(p,0) for p in shadow(C))
        assert s<=2*t+1 and len(set().union(*map(set,C)))<=t+2
        if t<3: assert not a
        assert (0 if t==1 else 3*s)+s+a <= (10+Fraction(20,d))*t
    S=set().union(*(shadow(C) for C in set(c.values()) if len(C)>=2))
    assert len(S)>=n*(n-1)//2-n*n//4
    assert (10+Fraction(20,d))*len(H)>=3*len(S)+len(T)+W
    assert (10+Fraction(20,d))*len(H)>=3*(n*(n-1)//2-n*n//4)+n*(n-1)//2-n*d-Fraction(n,2)
    return True

if __name__=='__main__':
    for n in (4,5):
        E=list(combinations(range(n),3))
        total=0
        for mask in range(1<<len(E)):
            H={e for i,e in enumerate(E) if (mask>>i)&1}
            if not literal(n,H): total+=audit(n,H)
        print(n,'exhaustive saturated',total,flush=True)
    R=Random(38157)
    for n in (6,7,8,9):
        E=list(combinations(range(n),3))
        for _ in range(12):
            R.shuffle(E)
            H=set()
            for e in E:
                if not simple(n,H|{e}): H.add(e)
            assert all(audit(n,H,d) for d in (1,2,3,24))
        print(n,'12 randomized saturated',flush=True)
    assert nonvacuous>0
    print("actual saturated cores with nonzero wedge weights",nonvacuous,flush=True)
    # Negative control: without a created semicycle the unique-shadow pair orbit
    # need not contain x; continued use of saturation is essential.
    H={(0,1,2),(1,2,3),(2,3,4)}
    assert not literal(6,H|{(0,1,5)}) and {0,1}<=set().union(*map(set,root_component(H,(0,1)))) and all(5 not in e for e in H)
    # Dense synthetic triangle-free case pushes the weighting beyond a small
    # vacuous degree core. Check direct pair vs independent middle-vertex sum.
    for p,q in [(24,24),(24,49),(25,200),(96,127)]:
        G={(i,p+j) for i in range(p) for j in range(q)}
        N=distances(p+q,G)
        W=sum((len(N[a]&N[b])*(Fraction(1,2*len(N[a]))+Fraction(1,2*len(N[b]))) for a,b in combinations(N,2)))
        assert W==Fraction(p*(p-1)+q*(q-1),2)>=len(G)-Fraction(p+q,2)
    # Exhaustive rational numerical envelope check, including threshold boundaries.
    for d in range(24,150):
        for t in range(3,300):
            assert (4+min(1,Fraction(t+2,d)))*(2*t+1) <= (10+Fraction(20,d))*t
    print('negative control, dense graph projection, rational envelope passed',flush=True)

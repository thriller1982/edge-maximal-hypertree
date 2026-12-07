"""Exhaustive small free-pair tests; independent counts, construction controls."""
from collections import Counter
from itertools import combinations, product
from random import Random
from portal_nowrap import branch, extends, Orient
from stress import literal, simple, pairs, pair, triple, conn, shadow

def minimum_audit(n):
    es=list(combinations(range(n),3))
    accepted=0
    for mask in range(1<<len(es)):
        H={e for i,e in enumerate(es) if (mask>>i)&1}
        ok=not literal(n,H)
        assert ok==(not simple(n,H))
        if not ok: continue
        accepted+=1
        seen=set()
        while H:
            degrees=Counter(p for e in H for p in pairs(e))
            p=next(p for p,c in degrees.items() if c==1)
            assert p not in seen
            seen.add(p)
            H.remove(next(e for e in H if p in pairs(e)))
    return accepted

def extra_controls():
    N,n,H,forbidden=branch(1,3,20)
    assert not literal(N,H)
    # Remove an entire class of cross links. The change is semicycle-safe,
    # but mixed old triples are no longer sealed.
    k=3
    Z0=set(range(n+1,n+1+3*k))
    Z1=set(range(n+1+7*k,n+1+10*k))
    W0=set(range(n+1+3*k,n+1+6*k))
    W1=set(range(n+1+10*k,n+1+13*k))
    no_cross=H-{triple(n,a,b) for a,b in (set(product(Z0,W1))|set(product(Z1,W0)))}
    assert no_cross!=H and not literal(N,no_cross)
    mixed=(0,1,6)
    assert mixed not in H and literal(N,H|{mixed}) and not literal(N,no_cross|{mixed})
    # Force the completion's new shadow to overlap the base's old portal
    # pair. At least one forbidden overlap really does create a semicycle.
    V,G,A=extends(N,n,H)
    assert not literal(V,G)
    additions=[triple(x,N+2*(x-n),a) for x,old in A.items() for a in old]
    rejects=[e for e in additions if Orient(G|{e}).cyclic()]
    assert rejects and all(literal(V,G|{e}) for e in rejects)
    # K4^3 has no free shadow pair; allowing semicycles breaks the lemma.
    K=set(combinations(range(4),3))
    assert literal(4,K) and all(v>1 for v in Counter(p for e in K for p in pairs(e)).values())
    return len(rejects),len(additions)

def greedy(n,H,seed):
    T=set(H)
    rng=Random(seed)
    es=list(combinations(range(n),3))
    rng.shuffle(es)
    for e in es:
        if e not in T and not literal(n,T|{e}):
            T.add(e)
    assert not simple(n,T)
    assert all(e in T or simple(n,T|{e}) for e in es)
    return T

def star_audit():
    disconnected=0
    for n in range(3,8):
        for seed in range(8):
            H=greedy(n,set(),seed)
            disconnected+=not conn(n,H)
            J=H|{(v,n,n+1) for v in range(n)}
            assert len(J)==len(H)+n
            assert not literal(n+2,J) and conn(n+2,J)
            for e in combinations(range(n+2),3):
                if e not in J: assert simple(n+2,J|{e})
    return disconnected

def numerics():
    rng=Random(294477)
    rounds=0
    for j in range(6,161):
        p,k,S=6**j,3**(j+1),2**(j+1)
        for n in (p,p+1,6*p-1,*(rng.randrange(p,6*p) for _ in range(10))):
            if n<2000*k: continue
            P=14*k+1
            e=(3*((n-(3*P+2))%4))%4
            P+=e
            r=(n-(3*P+2))//4
            N=4*r
            assert N+3*P+2==n and 0<=r<=k*2**j
            exact=2*r*r+18*k*k+4*k*S+6*r+P*2*N+P*S*S+6*P*(N+3*P)+N+3*P
            assert 8*exact<=n*n+2048*k*n
            rounds+=1
    return rounds

if __name__=='__main__':
    print('exhaustive free-pair accepted counts', {n:minimum_audit(n) for n in range(3,6)})
    print('removed-cross, illegal-gadget and K4 negative controls:', extra_controls())
    print('40 independent saturated-to-hypertree star tests; originally disconnected:', star_audit())
    print('exact order and edge budget checks, including scale boundaries:', numerics())

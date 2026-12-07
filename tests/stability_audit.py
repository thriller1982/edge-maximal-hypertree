"""Independent finite/seeded audit of the quantified shadow stability bound."""
from itertools import combinations
from random import Random
from fractions import Fraction
from completion_audit import greedy
from stress import pair, pairs, literal, simple

def measurements(n,G,v,A=None):
    if A is None: A={j for j in range(n) if j!=v and pair(j,v) in G}
    B=set(range(n))-A
    same=sum((a in A)==(b in A) for a,b in G)
    cross=len(A)*len(B)-(len(G)-same)
    distance=2*(same+cross)
    return (len(A)-len(B))**2,cross,distance

def one_common(G):
    seen=set()
    by={}
    for a,b in G:
        by.setdefault(a,set()).add(b)
        by.setdefault(b,set()).add(a)
    for a,b in G:
        if len(by[a]&by[b])>1: return False
    return True

def checks(n,G,deficit=None):
    deg=[0]*n
    for a,b in G: deg[a]+=1;deg[b]+=1
    assert sum(deg)==2*len(G)
    v=max(range(n),key=deg.__getitem__)
    I,C,D=measurements(n,G,v)
    d=max(0,n*n-4*len(G)) if deficit is None else deficit
    return I<=d+2*n and 2*C<=d+2*n and 2*D<=3*d+8*n

def tight_components(H):
    left=set(H)
    out=[]
    while left:
        root=left.pop()
        seen={root}
        shell=[root]
        while shell:
            e=shell.pop()
            new={f for f in left if len(set(e)&set(f))==2}
            left-=new
            seen|=new
            shell.extend(new)
        out.append(seen)
    return out

def mixed(e,A):
    return 0<sum(a in A for a in e)<3

def check_local_growth():
    n=5
    V=list(combinations(range(n),3))
    checks=0
    for mask in range(1<<len(V)):
        H={e for i,e in enumerate(V) if mask>>i&1}
        for C in tight_components(H):
            T=set().union(*(pairs(e) for e in C))
            for color in range(1<<(n-1)):
                A={x for x in range(n) if color>>x&1}
                S=2*sum((a in A)==(b in A) for a,b in T)
                assert 2*sum(mixed(e,A) for e in C)+S<=4*len(C)+2
                checks+=1
    # Merging two pair-disjoint monochromatic components violates
    # the one-component budget if the adjacency assumption is dropped.
    H={(0,1,2),(3,4,5)}
    assert 2*len(set().union(*(pairs(e) for e in H)))>4*len(H)+2
    return checks

def quantified(n,H,force_balance=False):
    U=set(combinations(range(n),2))
    comps=tight_components(H)
    T=set().union(*(pairs(e) for e in H))
    S=set().union(*(pairs(e) for C in comps if len(C)>1 for e in C))
    R=U-S
    G=U-T
    v=max(range(n),key=lambda v:sum(v in e for e in R))
    A={a for a in range(n) if a!=v and pair(a,v) in R}
    I,_,D=measurements(n,G,v,A)
    E=40*len(H)+15*n-5*n*n
    assert 3*I<=E+6*n and 6*D<=21*E+168*n
    assert sum(mixed(e,A) for e in H)<=500*(E+n)
    if force_balance:
        A=set(range(n//2))
        I,_,D=measurements(n,G,v,A)
    if min(len(A),n-len(A))*4<n:return 0
    N=[{j for j in range(n) if j!=i and pair(i,j) in G} for i in range(n)]
    def q(i): return Fraction(1,len(N[i])) if len(N[i])>=5 else 0
    W=sum((q(a)+q(b))*len(N[a]&N[b]) for a,b in T)
    assert W>=2*len(G)-11*n
    bad={a for a in range(n) if 8*len(N[a])<n}
    assert len(bad)*n<=8*D
    small={z for C in comps if 16*len(C)<=n for e in C for z in pairs(e)}
    for a,b in small:
        for x,y in [(a,b),(b,a)]:
            if x not in bad: assert q(x)*len(N[x]&N[y])<=Fraction(1,2)
    assert 2*len(small)<=2*I+12*D+22*n
    return len(small)

def main():
    good=0
    for n in range(2,7):
        universe=list(combinations(range(n),2))
        for mask in range(1<<len(universe)):
            G={e for i,e in enumerate(universe) if mask>>i&1}
            if one_common(G):
                good+=1
                assert checks(n,G)
    rng=Random(57791323)
    for _ in range(360):
        n=rng.randrange(7,40)
        A=rng.randrange(0,n)
        G={(a,b) for a in range(A) for b in range(A,n) if rng.random()<rng.random()}
        assert checks(n,G)
    for n in range(4,9):
        allP=set(combinations(range(n),2))
        for seed in range(9):
            H=greedy(n,set(),seed)
            P={e:pairs(e) for e in H}
            N=set().union(*(P[e] for e in H if any(e!=f and P[e]&P[f] for f in H)))
            G=allP-N
            assert one_common(G)
            v=max(range(n),key=lambda v:sum(v in e for e in G))
            I,C,D=measurements(n,G,v)
            E=40*len(H)+15*n-5*n*n
            assert 3*I<=E+6*n and 6*C<=E+6*n and 6*D<=3*E+24*n
            quantified(n,H)
    neg=set(combinations(range(8),2))
    assert not one_common(neg) and not checks(8,neg)
    small=0
    for n in [16,20]:
        for seed in range(2):
            H=greedy(n,set(),seed+100)
            small+=quantified(n,H)
    star=greedy(5,set(),27)
    n=5
    for k in range(7):
        star|={(a,n,n+1) for a in range(n)}
        n+=2
        if n>=17:
            assert not literal(n,star)
            assert all(e in star or simple(n,star|{e}) for e in combinations(range(n),3))
            small+=quantified(n,star,True)
    assert small>0
    print('component monochromatic budget:',check_local_growth(),'exhaustive cases; disconnected negative control detected')
    print('stability small-support pressure:',small,'small shadow pairs in six larger saturated systems')
    print('stability:',good,'exhaustive edge-disjoint-triangle graphs, 360 random bipartite graphs, 45 saturated hypergraphs; negative control detected')

if __name__=='__main__':
    main()

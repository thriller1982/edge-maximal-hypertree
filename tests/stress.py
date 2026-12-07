"""Two independent semicycle recognizers, fixed seeds, no packages."""
from itertools import combinations, permutations
from random import Random
from collections import defaultdict
import argparse

def pair(a,b): return (a,b) if a<b else (b,a)
def triple(a,b,c): return tuple(sorted((a,b,c)))
def pairs(e): return set(combinations(e,2))

# Literal definition: distinct edge windows, vertex repeats allowed,
# look for any initial/final repeated vertex after >=1 window.
def literal(n,H):
    p=defaultdict(list)
    for e in H:
        for a,b,c in permutations(e): p[a,b].append((c,e))
    def walk(start,b,c,used):
        if c==start: return True
        for d,e in p[b,c]:
            if e not in used and walk(start,c,d,used|{e}): return True
        return False
    return any(walk(a,b,c,{e}) for e in H for a,b,c in permutations(e))

# Independent approach restricts to internally simple closed sequences.
# Consecutive window membership uses the set, not the pair transition table.
def simple(n,H):
    def walk(steps, used_vertices, used_edges):
        a,b=steps[-2:]
        for c in range(n):
            if c!=steps[0] and c in used_vertices: continue
            e=triple(a,b,c)
            if e not in H or e in used_edges: continue
            if c==steps[0]: return True
            if walk(steps+(c,),used_vertices|{c},used_edges|{e}): return True
        return False
    return any(walk((a,b,c),set(e),{e}) for e in H for a,b,c in permutations(e))

def components(H):
    parts=[]
    for e in sorted(H):
        join=[]; leave=[]
        for C in parts:
            (join if any(len(set(e)&set(f))==2 for f in C) else leave).append(C)
        parts=leave+[{e}.union(*join)]
    return parts

def shadow(H): return set().union(*(pairs(e) for e in H))
def active(n,C):
    # Candidate pairs that can start an actual 3-edge simple tight chain.
    return {pair(a,b) for a,b,c,d,e in permutations(range(n),5)
            if triple(a,b,c) in C and triple(b,c,d) in C and triple(c,d,e) in C}

def conn(n,H):
    def explore(s,seen):
        for c in range(n):
            if c in seen or triple(*s[-2:],c) not in H: continue
            T=seen|{c}
            yield T
            yield from explore(s+(c,),T)
    covered=shadow(H)
    for e in H:
        for s in permutations(e):
            for vertices in explore(s,set(e)):
                covered.update(combinations(sorted(vertices),2))
    return len(covered)==n*(n-1)//2

def audit(n,H,recognizers=False):
    allE=set(combinations(range(n),3)); allP=set(combinations(range(n),2))
    f=literal(n,H)
    if recognizers: assert f==simple(n,H), (n,H)
    if f: return None
    P=components(H)
    S=set().union(*(shadow(c) for c in P if len(c)>=2))
    T=shadow(H)
    A=set().union(*(active(n,c) if len(c)<=5 else shadow(c) for c in P if len(c)>=3))
    for c in P:
        assert len(shadow(c))<=2*len(c)+1
        if len(c)==3: assert len(active(n,c))<=2
    for e in allE-H:
        H1=H|{e}
        cycle=simple(n,H1)
        if recognizers: assert cycle==literal(n,H1), (n,H,e)
        if not cycle: continue
        assert pairs(e)&S, (n,H,e)
        if len(pairs(e)&T)==1: assert (pairs(e)&T)<=A, (n,H,e)
    if not all(simple(n,H|{e}) for e in allE-H): return None
    G=allP-T; R=allP-S
    triangles={e for e in allE if pairs(e)<=R}
    assert len(shadow(triangles)) == 3*len(triangles)
    if n>=4: assert len(R)<=n*n//4
    D={pair(b,c) for a,b,c in permutations(range(n),3) if pair(a,b) in G and pair(a,c) in G}
    assert 2*len(D)>=2*len(G)-n and D<=A
    if n>=4: assert 45*len(H)>= 16*(n*(n-1)//2-n*n//4) + 2*(n*(n-1)//2)-n
    return conn(n,H)

def run(max_n,seeds):
    counts=defaultdict(int)
    for n in range(3, max_n+1):
        edges=list(combinations(range(n),3))
        for mask in range(1<<len(edges)):
            H={e for i,e in enumerate(edges) if mask>>i&1}
            c=audit(n,H,True)
            if c is not None: counts[n,'saturated']+=1
            if c is True: counts[n,'hypertree']+=1
        print(n,{key[1]:val for key,val in counts.items() if key[0]==n},flush=True)
    rng=Random(9370705)
    for n in range(max_n+1, 10):
        n_sat=n_conn=0; best=10**9
        edges=list(combinations(range(n),3))
        for seed in range(seeds):
            H=set()
            rng.shuffle(edges)
            for e in edges:
                if not simple(n,H|{e}): H.add(e)
            c=audit(n,H)
            assert c is not None
            n_sat+=1
            if c: n_conn+=1; best=min(best,len(H))
        print(n, 'random saturated',n_sat,'chain-connected',n_conn,'best',best if n_conn else None,flush=True)

def negative():
    H={(0,1,2),(0,1,3),(0,1,4)}
    assert conn(5,H) and not literal(5,H)
    assert not literal(5,H|{(2,3,4)})
    # Edge-disjoint triangles are essential for the graph bound: K4 fails it.
    assert len(set(combinations(range(4),2)))>4
    # Nonsimple initial path can close even though its prefix is not cyclic.
    assert literal(4,{(0,1,2),(0,2,3),(0,1,3)})
    # Sharp necessity of a 3-edge old chain in the unique-shadow-pair case.
    H={(0,1,2),(1,2,3),(2,3,4)}
    e=(0,1,4)
    assert not literal(5,H) and literal(5,H|{e}) and pairs(e)&shadow(H)=={(0,1)}
    print('negative controls passed',flush=True)

if __name__=='__main__':
    parser=argparse.ArgumentParser()
    parser.add_argument('--exhaustive',type=int,default=5)
    parser.add_argument('--seeds',type=int,default=24)
    a=parser.parse_args()
    negative()
    run(a.exhaustive,a.seeds)

"""Purely symbolic overapproximation by edge kind and slot permutation."""
from itertools import permutations,product
from collections import Counter,defaultdict
from functools import cache

# Family slots ordered as in the paper. side of B can differ on z,w.
def K(f,s=-1,t=-1):
    return (f,s,t)
ks=([K('B',s,t) for s,t in product(range(2),repeat=2)]+
    [K('P',s) for s in range(2)]+[K('E',s,j) for s,j in product(range(2),repeat=2)]+
    [K('K',s) for s in range(2)]+[K('F',s,j) for s,j in product(range(2),repeat=2)])
def tags(k):
    f,s,t=k
    if f=='B':return ('v',f'z{s}',f'w{t}')
    if f=='P':return (f'z{s}',f'w{s}',f'q{s}')
    if f=='E':return (f'w{s}' if s==0 else f'z{s}', f'q{s}',f'o{s}{t}')
    if f=='K':return (f'q{s}',f'o{s}0',f'o{s}1')
    if f=='F':return (f'o{s}0',f'o{s}1',f'o{s}{t}')
def allowed(k,h,ps,qs):
    f,s,t=k;g,r,u=h
    if f=='B' and g=='B':return ps in ({0,1},{0,2}) and qs in ({0,1},{0,2})
    if s!=r and f!='B' and g!='B':return False
    if f=='B' and g=='P':return ps=={1,2} and qs=={0,1}
    if g=='B' and f=='P':return qs=={1,2} and ps=={0,1}
    if f=='P' and g=='E':return ps==({1,2} if s==0 else {0,2}) and qs=={0,1}
    if g=='P' and f=='E':return qs==({1,2} if r==0 else {0,2}) and ps=={0,1}
    if f=='E' and g=='K':return ps=={1,2} and qs=={0,t+1}
    if g=='E' and f=='K':return qs=={1,2} and ps=={0,u+1}
    if f=='K' and g=='F':return ps=={1,2} and qs=={0,1}
    if g=='K' and f=='F':return qs=={1,2} and ps=={0,1}
    if f=='F' and g=='F':return ps==qs=={0,1}
    return False
states=[(k,p) for k in ks for p in permutations(range(3))]
def nexts():
    G={x:[] for x in states}
    for x,y in product(states,repeat=2):
        k,p=x;h,q=y
        a=tags(k);b=tags(h)
        if (a[p[1]],a[p[2]])!=(b[q[0]],b[q[1]]):continue
        if allowed(k,h,set(p[1:]),set(q[:2])):G[x].append(y)
    return G
def endpoints(path):
    a,b=path[0];c,d=path[-1]
    return tags(a)[b[0]],tags(c)[d[2]]
if __name__=='__main__':
    G=nexts()
    bad=Counter()
    pats=defaultdict(set)
    lens=Counter()
    def walk(p):
        lens[len(p)]+=1
        a,b=endpoints(p)
        if a==b:
            fs=tuple(x[0][0] for x in p)
            bad[a,fs]+=1
            pats[a,fs].add(tuple(t[1] for t in p))
        for q in G[p[-1]]:
            assert q not in p,(p,q)
            walk(p+[q])
    for s in states:walk([s])
    print('states',len(G),'directed edges',sum(map(len,G.values())),'lengths',sorted(lens.items()))
    for (tag,pattern),nr in sorted(bad.items()):
        print(tag,''.join(pattern),nr)

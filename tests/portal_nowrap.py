"""Independent no-wrap implementation, with ordered-state and literal audits."""
from collections import defaultdict
from itertools import combinations, permutations, product
from random import Random
from stress import literal, pair, shadow, triple

def branch(j, r, seed):
    rng=Random(seed)
    K=3**j
    D=sorted(sum(bit*3**i for i, bit in enumerate(bits))
             for bits in product((0,1), repeat=j))
    assert len(set(D))==2**j and all(d<K for d in D)
    def canon(e): return tuple(sorted(e))
    def port(s,q,d): return (('Z',s,q-d), ('W',s,q+d), ('Q',s,q))
    def root(e): return ('V',0,0),e[0],e[1]
    # Pair colors in a random order, assign per-side hub IDs independently.
    choices=[(q,d,e) for q in range(K,2*K)
             for d,e in zip(D[::2],D[1::2])]
    O=[('O',s,2*i+f) for s in (0,1) for i in range(r) for f in range(2)]
    P=[('V',0,0)]+[(role,s,i) for s in (0,1)
       for role,Z in [('Z',range(3*K)),('W',range(3*K)),('Q',range(K,2*K))]
       for i in Z]
    labels={v:i for i,v in enumerate(O+P)}
    def nums(e): return triple(*(labels[v] for v in e))
    ports={port(s,q,d) for s,q,d in product((0,1),range(K,2*K),D)}
    cells={(z,w) for z,w,q in ports}
    cross={(( 'Z',s,z),('W',1-s,w)) for s,z,w in product((0,1),range(3*K),range(3*K))}
    H=set(nums(root(e)) for e in cells|cross)
    H.update(map(nums,ports))
    for s in (0,1):
        order=choices.copy()
        rng.shuffle(order)
        for i,(q,d,e) in enumerate(order[:r]):
            a,b=('O',s,2*i),('O',s,2*i+1)
            ea,eb=port(s,q,d),port(s,q,e)
            H.add(nums((ea[s==0],ea[2],a)))
            H.add(nums((eb[s==0],eb[2],b)))
            H.add(nums((ea[2],a,b)))
            H.update(nums((a,b,('O',s,leaf))) for leaf in range(2*i+2,2*r))
    return len(labels), len(O), H, nums(root((port(0,K,D[0])[0],port(0,K,D[1])[1])))

class Orient:
    def __init__(self,H):
        self.link=defaultdict(set)
        for e in H:
            for a,b,c in permutations(e):
                self.link[a,b].add(c)

    def next(self,a,b,c):
        for d in self.link.get((b,c),()):
            if d!=a: yield b,c,d

    def cyclic(self):
        for a,b in self.link:
            frontier=[(a,b,c) for c in self.link[a,b]]
            visited=set(frontier)
            while frontier:
                node=frontier.pop()
                if node[-1]==a: return True
                for k in self.next(*node):
                    if k not in visited:
                        visited.add(k)
                        frontier.append(k)
        return False

    def endpoints(self,old):
        reach=set()
        for (a,b),cs in self.link.items():
            if a>=old: continue
            frontier=[(a,b,c) for c in cs]
            visited=set(frontier)
            while frontier:
                u,v,w=frontier.pop()
                if a!=v and a!=w:
                    reach.add((a,*pair(v,w)))
                for nxt in self.next(u,v,w):
                    if nxt not in visited:
                        visited.add(nxt); frontier.append(nxt)
        return reach

def extends(N,n,H):
    sh=shadow(H)
    K=set(H)
    A={}
    for x in range(n,N):
        i=N+2*(x-n)
        A[x]={a for a in range(n) if pair(x,a) in sh}
        for a in range(n):
            K.add(triple(i,i+1,a))
            if a not in A[x]: K.add(triple(i,x,a))
    return N+2*(N-n),K,A

def main():
    oldcount=exceptions=0
    for j,r,seed in [(1,1,6),(1,2,7),(1,3,8),(2,3,39),(2,7,40)]:
        N,n,H,cross=branch(j,r,seed)
        o=Orient(H)
        assert not o.cyclic()
        if j==1: assert not literal(N,H)
        reached=o.endpoints(n)
        for a,b,c in combinations(range(n),3):
            if (a,b,c) in H: continue
            assert any(x in reached for x in [(a,b,c),(b,a,c),(c,a,b)])
            oldcount+=1
        V,J,A=extends(N,n,H)
        if j==1:
            assert not Orient(J).cyclic()
            assert not literal(V,J)
            for a,b in combinations(range(n),2):
                for x in range(n,V):
                    e=(a,b,x)
                    if e in J: continue
                    # Audit only corners for the larger j=1 cases by
                    # direct independent witnesses readable in the proof.
                    if x>=N:
                        y=x+1 if (x-N)%2==0 else x-1
                        path=[a,y,x,b,a]
                    elif a not in A[x] and b not in A[x]:
                        y=N+2*(x-n)
                        path=[a,y,x,b,a]
                    elif (a in A[x]) != (b in A[x]):
                        aa,bb=(a,b) if a in A[x] else (b,a)
                        y=N+2*(x-n)
                        path=[aa,y+1,y,bb,x,aa]
                    else:
                        exceptions+=1
                        continue
                    windows=[triple(*path[i:i+3]) for i in range(len(path)-2)]
                    assert windows[-1]==e and len(set(windows))==len(windows)
                    assert all(w in J for w in windows[:-1])
        assert sum(map(len,A.values()))==2*n and max(map(len,A.values()))<=2**j
        # Deliberately add a forbidden crossed same-color cell; two
        # completely different recognizers must detect the new semicycle.
        assert cross not in H
        X=H|{cross}
        assert Orient(X).cyclic() and literal(N,X)
        print('nowrap',j,r,'V',N,'m',len(H),'gadget_m',len(J),'crossed-cell negative control OK',flush=True)
    print('certified absent old triples',oldcount,'one-portal exceptional candidates visited',exceptions)

if __name__=='__main__':
    main()

from itertools import product,combinations
from portal_nowrap import Orient,extends
from stress import literal,triple
from math import isqrt
from pathlib import Path
from role_certificate import differences,read_array
from port_automaton import allowed,states,tags,endpoints
from ast import literal_eval
from diagonal_failures import interface_reuse,arm_orientation
from collections import Counter
import re
import random

def build(K,r,seed=None):
    O=[('old',s,j) for s,j in product(range(2),range(2*r))]
    P=[('v',0,0)]+[(kind,s,j) for kind,J in [('z',2*K),('w',2*K),('q',K)]
         for s,j in product(range(2),range(J))]
    idx={p:i for i,p in enumerate(O+P)}
    E=[]
    v=('v',0,0)
    for s in (0,1):
        E.extend((v,('z',s,i),('w',1-s,j)) for i,j in product(range(2*K),repeat=2))
        E.extend((v,('z',s,i),('w',s,i)) for i in range(2*K))
        E.extend((('z',s,i),('w',s,i),('q',s,j)) for i,j in product(range(2*K),range(K)))
        slots=list(range(K*K))
        if seed is not None:
            random.Random(seed+71*s).shuffle(slots)
        for i,slot in enumerate(slots[:r]):
            c,j=divmod(slot,K)
            q=('q',s,c);a,b=('old',s,2*i),('old',s,2*i+1)
            role='w' if s==0 else 'z'
            E.extend([(a,q,(role,s,2*j)),(b,q,(role,s,2*j+1)),(q,a,b)])
            E.extend((a,b,('old',s,u)) for u in range(2*i+2,2*r))
    F={triple(*(idx[a] for a in e)) for e in E}
    neg=triple(idx[v],idx['z',0,0],idx['w',0,1])
    return len(idx),4*r,F,neg


def roles():
    """Derive the four additional directed overlaps from their slots."""
    txt=(Path(__file__).resolve().parents[1]/'Lean'/'ReuseRolesData.lean').read_text()
    m=re.search(r'def next .*? := #(\[.*?\n\])',txt,re.S)
    table,ranks=literal_eval(m[1]),read_array(txt,'ranks')
    expected=[[] for _ in states]
    for i,j in product(range(len(states)),repeat=2):
        (k,p),(h,q)=states[i],states[j]
        a,b=tags(k),tags(h)
        L,R=set(p[1:]),set(q[:2])
        if (a[p[1]],a[p[2]]) != (b[q[0]],b[q[1]]): continue
        if allowed(k,h,L,R) or (k[0]==h[0]=='P' and k[1]==h[1] and L==R=={0,1}):
            expected[i].append(j)
    assert len(table)==len(ranks)==96 and not differences(table,expected)
    assert sum(map(len,table))==108
    assert all(ranks[i]>ranks[j] for i,row in enumerate(table) for j in row)
    same=Counter()
    for root in range(len(states)):
        counts=Counter({(root,1):1})
        for i in sorted(range(len(states)),key=ranks.__getitem__,reverse=True):
            for length in range(1,13):
                c=counts[i,length]
                if not c: continue
                if length>=3:
                    a,b=endpoints([states[root],states[i]])
                    if a==b: same[a,length]+=c
                for j in table[i]: counts[j,length+1]+=c
    assert sum(same.values())==8 and {length for a,length in same}=={3,5}
    i=next(i for i,row in enumerate(table) if states[i][0][0]=='P'
           and any(states[j][0][0]=='P' for j in row))
    j=next(j for j in table[i] if states[j][0][0]=='P')
    table[i].remove(j)
    assert differences(table,expected)=={(i,j)}
    print('shared-cell roles: 96 states, 108 transitions, 8 returns; plug-overlap deletion control passed')

def scale():
    R=random.Random(981216)
    sample=set(range(2602,5500))
    for _ in range(3000):
        t=R.randrange(53,2**100)
        sample.update((t*t-1,t*t,t*t+1))
    for n in sorted(sample):
        k=isqrt(n-1)+1
        assert (k-1)**2<n<=k*k<=4*n and 50*k<=n
        P=14*k+1
        t=(n-3*P-2)%4
        e=(3*t)%4
        P+=e
        N=n-3*P-2
        assert N%4==0 and 0<=N<=n and N//4<=k*k
        r=N//4
        M=2*r*r+26*k*k+6*r+2*P*N+P*(99*k)**2+2*(3*P)*(N+3*P)+(N+3*P)
        assert max(0,8*M-n*n)**2<=16000000**2*n**3
        assert (n-3*(14*k+1+(e+1)%4)-2)%4
    print('shared-cell exact order and integer error:', len(sample),'scales; wrong-residue controls passed')

if __name__=='__main__':
    roles()
    scale()
    checked=literal_checked=0
    configs=[(2,2,None),(2,4,None),(3,3,None),(3,7,None),(4,8,None)]
    configs += [(k,r,t) for k in (2,3) for r in range(2,min(5,k*k+1)) for t in range(3)]
    for k,r,seed in configs:
        n,N,H,neg=build(k,r,seed)
        assert not Orient(H).cyclic() and not literal(n,H),(k,r,H)
        rev=Orient(H).endpoints(N)
        for a,b,c in combinations(range(N),3):
            if (a,b,c) in H:continue
            assert (a,b,c) in rev or (b,a,c) in rev or (c,a,b) in rev
            checked+=1
            if r==2:
                assert literal(n,H|{(a,b,c)})
                literal_checked+=1
        assert neg not in H and literal(n,H|{neg}) and Orient(H|{neg}).cyclic()
        V,J,A=extends(n,N,H)
        assert not literal(V,J)
        assert max(map(len,A.values()))<=2*k
    print('shared-cell constructions:',len(configs),'both recognizers agree, crossed-cell controls passed; old seals:',checked,'of which literal additions:',literal_checked)
    interface_reuse(build)
    arm_orientation(build)

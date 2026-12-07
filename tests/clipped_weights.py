"""Independent exact-rational red team for the clipped reciprocal bound."""
from fractions import Fraction as F
from itertools import combinations
from random import Random
from stress import pair, shadow
from completion_audit import greedy

def q(d):return F(1,max(d,5))
def bare(d):return F(1,d)

def edge_energy(a,b,Q):
    A,B=Q(a),Q(b)
    return b*A+a*B-F(5,2)*(a*B*B+b*A*A)

def pairs_audit():
    count=0
    for a in range(1,241):
        for b in range(1,241):
            rhs=2-F(5,2)*(F(1,a)+F(1,b))
            assert edge_energy(a,b,q)>=rhs
            count+=1
    assert edge_energy(1,36,bare)<2-F(5,2)*(F(1,1)+F(1,36))
    return count

def graph_audit(n,G):
    N=[{b for b in range(n) if a!=b and pair(a,b) in G} for a in range(n)]
    for a in range(n):
        assert sum(len(N[a]&N[b]) for b in range(n) if b!=a)==sum(len(N[b])-1 for b in N[a])
    W=F(0);P=F(0)
    for a,b in combinations(range(n),2):
        c=len(N[a]&N[b])
        W+=c*(q(len(N[a]))+q(len(N[b])))/2
        P+=c*q(len(N[a]))*q(len(N[b]))
    assert W-F(5,2)*P>=len(G)-F(7,4)*n

def graph_suite():
    count=0
    for n in range(2,6):
        es=list(combinations(range(n),2))
        for mask in range(1<<len(es)):
            graph_audit(n,{e for i,e in enumerate(es) if mask>>i&1})
            count+=1
    rng=Random(398043)
    for _ in range(96):
        n=rng.randrange(6,38)
        hi=rng.randrange(n)
        G={(a,b) for a,b in combinations(range(n),2) if rng.random()<
           (0.8 if a<hi or b<hi else .08)}
        graph_audit(n,G)
        count+=1
    return count

def hypergraphs():
    checked=0
    for n in range(4,11):
        for seed in range(8):
            H=greedy(n,set(),7000+seed)
            G=set(combinations(range(n),2))-shadow(H)
            graph_audit(n,G)
            assert 40*len(H)+15*n>=5*n*n
            checked+=1
    return checked

if __name__=='__main__':
    print('clipped weights:',pairs_audit(),'degree pairs and unclipped negative control;')
    print('clipped weights:',graph_suite(),'exhaustive/random graphs;',hypergraphs(),'saturated systems meet the tightened bound')

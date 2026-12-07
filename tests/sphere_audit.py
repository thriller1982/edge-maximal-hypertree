"""Independent audit of the no-carry sphere input and large-scale budget."""
from collections import Counter, defaultdict
from itertools import product
from random import Random

def dp_counts(h,t):
    cnt=Counter({0:1})
    for _ in range(t):
        new=Counter()
        for r,n in cnt.items():
            for a in range(h):
                new[r+a*a]+=n
        cnt=new
    return cnt

def encode(v,b):
    # Opposite direction from the recursive little-endian Lean function:
    # Horner folding the reversed vector, then separately decode.
    z=0
    for a in reversed(v):
        z=z*b+a
    return z

def decode(z,b,t):
    out=[]
    for _ in range(t):
        z,d=divmod(z,b)
        out.append(d)
    assert z==0
    return tuple(out)

def finite_cases():
    checked=0
    bad=[]
    for h,t in [(2,2),(2,5),(3,2),(3,5),(4,4),(5,4),(6,3),(8,3),(4,6)]:
        cnt=dp_counts(h,t)
        paths=defaultdict(list)
        for v in product(range(h),repeat=t):
            paths[sum(x*x for x in v)].append(v)
        assert cnt=={k:len(v) for k,v in paths.items()}
        r=max(cnt,key=cnt.__getitem__)
        assert (t*h*h+1)*cnt[r]>=h**t
        if t>=3 and h==2**t:
            assert cnt[r]>=2**(t*(t-3))
        for r,V in paths.items():
            D={encode(v,2*h) for v in V}
            assert len(D)==len(V)
            assert all(decode(z,2*h,t) in V for z in D)
            for a in D:
                for b in D:
                    checked+=1
                    assert a==b or (a+b)%2 or (a+b)//2 not in D
            X={encode(v,h) for v in V}
            if any(a!=b and (a+b)%2==0 and (a+b)//2 in X for a in X for b in X):
                bad.append((h,t,r))
        # Removing the equal-norm condition must create a progression.
        if h>=3:
            D={encode(v,2*h) for R in (0,1,4) for v in paths[R]}
            assert {0,1,2}<=D
    assert bad, 'no-carry negative control failed to produce a progression'
    return checked,len(bad)

def scale_cases():
    checked=0
    rng=Random(9430834)
    for t in range(26,66):
        p=t*(t+1); prev=2*(t-1)*(t-2); hi=2*t*(t-1)
        k=3*2**p
        # Use the worst-case certified |D| and test scale lower,
        # upper, and randomized interior orders including all residues.
        d=2**(t*(t-3))
        for n in (2**prev+1,2**hi,*[rng.randrange(2**prev+1,2**hi+1) for _ in range(6)]):
            assert 50*k<=n<=min(k*k,4*k*d)
            P0=14*k+1
            e=(-((n-(3*P0+2))%4))%4
            P=P0+e
            r=(n-3*P-2)//4
            assert n==4*r+3*P+2 and 0<=r<=k*d
            # Worst-case deck size for the exact edge expression
            # is bounded by k/3, independently of the chosen layer.
            s=2*(k//3)
            N=4*r
            m=2*r*r+18*k*k+4*k*s+6*r+2*P*N+P*s*s+6*P*(N+3*P)+N+3*P
            assert 8*m-n*n<=55296*2**(3*p)
            checked+=1
    return checked

if __name__=='__main__':
    pair_count,carry=finite_cases()
    print('sphere: DFS product vs radius dynamic programming; pair checks',pair_count)
    print('sphere negative controls: unequal layers and',carry,'unsafe-carry layers')
    print('sphere scale/arbitrary-order exact bounds',scale_cases())

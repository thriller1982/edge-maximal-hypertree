"""Mutations of the shared-cell proof inputs, not premises of the theorem."""
from itertools import product, combinations
from portal_nowrap import Orient
from stress import literal, triple


def interface_reuse(build):
    count=raw=0
    for k,r in [(1,1),(2,2),(2,4),(3,5),(4,8)]:
        n,N,H,_=build(k,r)
        def idx(s,a):
            return s*2*r+a
        def arm_for(a):
            return [tuple(x for x in edge if x!=a) for edge in H
                    if a in edge and sum(x<N for x in edge)==1][0]
        for s,(i,j),f,g in product((0,1),list(combinations(range(r),2)),(0,1),(0,1)):
            a,b,p=idx(s,2*i+f),idx(s,2*j+g),idx(s,2*i+(1-f))
            u,v=arm_for(a)
            q=next(x for x in (u,v) if triple(x,a,p) in H)
            c=u if v==q else v
            e=triple(b,c,q)
            assert e not in H
            win=(b,c,q,a,p,b)
            W=[triple(*win[t:t+3]) for t in range(4)]
            assert len(set(W))==4 and all(t in H|{e} for t in W)
            assert Orient(H|{e}).cyclic()
            if count%7==0:
                assert literal(n,H|{e})
                raw+=1
            count+=1
    print(count,'port-reuse mutations create a four-window semicycle,',raw,'checked with literal triple-window search')


def arm_orientation(build):
    checked=raw=0
    for k in (2,3,4):
        r=k*k
        n,N,H,_=build(k,r)
        # build enumerates v, all z, all w, then all colours.
        zz=lambda s,j:N+1+s*2*k+j
        ww=lambda s,j:N+1+4*k+s*2*k+j
        qq=lambda s,j:N+1+8*k+s*k+j
        for s,(c,d),i,f in product((0,1),list(combinations(range(k),2)),range(k),(0,1)):
            a=s*2*r+2*(c*k+i)+f
            ap=s*2*r+2*(c*k+i)+(1-f)
            b=s*2*r+2*(d*k+i)+f
            old,new=(ww,zz) if s==0 else (zz,ww)
            u,v=old(s,2*i+f),new(s,2*i+f)
            q,t=qq(s,c),qq(s,d)
            correct,wrong=triple(a,u,q),triple(a,v,q)
            assert correct in H and wrong not in H
            F=(H-{correct})|{wrong}
            route=[b,t,u,v,q,a,ap,b]
            witness=[triple(*route[i:i+3]) for i in range(6)]
            assert len(set(witness))==6 and set(witness)<=F
            assert Orient(F).cyclic()
            if checked%8==0:
                assert literal(n,F)
                raw+=1
            checked+=1
    print(checked,'arm orientation flips produced six-window semicycles,',raw,'checked by literal search')

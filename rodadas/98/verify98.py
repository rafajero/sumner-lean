from classify98 import *
from after97 import catalog10,run
from math import comb
def verify(d,module,old_res,catalog,control):
    d=Path(d); Q=q.mask([2,5,9,20]);Z=q.mask([2,4,5,8,13,14,18,19])
    old=catalog10(module,BASE);assert len(old)==319
    orbit_counts={int(a):int(b) for _,a,b in map(str.split,(d/'orbitlog').read_text().splitlines())}
    assert sum(k*v for k,v in orbit_counts.items())==comb(861,3)
    assert orbit_counts=={1:comb(210,3),7:31,21:4975593}
    short=set(); keys=set(); total=Counter(); support=Counter(); shared=[]
    results={};free=Counter();repairs=Counter();unique_samples=[]
    for line in (d/'spectra').read_text().splitlines():
        a,b,c,n,*zs=map(int,line.split()); results[a,b,c]=zs
    rot=lambda x,d: x if x<21 else 21+(x-21+d)%21
    for line in (d/'cases').read_text().splitlines():
        a,b,c,n,hasq,st,_=line.split();a,b,c,n,hasq=map(int,(a,b,c,n,hasq))
        es=[edges[k] for k in (a,b,c)];r=changed(BASE+es)
        orbit={tuple(sorted(tuple(sorted((rot(x,i),rot(y,i)))) for x,y in es)) for i in range(21)}
        assert len(orbit)==n and min(orbit) not in keys
        keys.add(min(orbit))
        if c<210:short.add((a,b,c))
        ends=set(sum((list(e) for e in es),[]))
        assert all(any(not (z>>x&1) and ((~r[x] if sign else r[x])&z).bit_count()<5 for x in ends)
                   for sign,z in old)
        if not hasq:
            zs=results.pop((a,b,c))
            for t,z in enumerate(zs):
                j=1+t%5
                if z:assert z.bit_count()==2*j and all(z>>x&1 or ((~m if t>=5 else m)&z).bit_count()>=j for x,m in enumerate(r))
            if not any(zs):
                free[st]+=n
                assert any(m.bit_count() not in (20,21) for m in r)
                for rows in (r,[q.V^m^(1<<i) for i,m in enumerate(r)]):
                    adj=[set(q.bits(m)) for m in rows]
                    assert all(q.v.reaches(q.v.V-{x},adj) for x in q.v.V)
                if st=='repair_1':
                    good=[]
                    for h in q.children(r,q.H):
                        aa,bb,u=q.sig(r,h)
                        if min(aa,bb)>=5 and u>=10:
                            i=next(i for i in range(12) if h[i]!=q.H[i])
                            good.append((i,h[i]))
                    assert good[0][0]==0
                    repairs[len(good)]+=n
                    if len(good)==1:unique_samples.append((es,good[0]))
        if st=='blocked' and not hasq:
            assert all(Z>>x&1 or (r[x]&Z).bit_count()>=4 for x in range(42))
            shared.append(set(map(int,run(catalog,r).split())))
            assert {('i' if t>=5 else 'o')+str(1+t%5) for t,z in enumerate(zs) if z}==set(run(old_res,r,[21]).split())
            h=list(q.H)
            for i,w in [(0,6),(1,14),(0,15)]:
                assert q.destinations(r,tuple(h),i)>>w&1;h[i]=w
            aa,bb,ab=q.sig(r,tuple(h));assert min(aa,bb)>=5 and ab>=10
        if st=='blocked':support[hasq]+=n
        total[st]+=n
    print("reserve-free by state",free,"simple repair multiplicities",repairs,"unique representatives",unique_samples)
    assert not results and support=={0:42,1:40}
    reference={tuple(map(int,l.split())) for l in Path(control).read_text().splitlines() if not l.startswith('pair')}
    assert short==reference and len(short)==218
    assert len(shared)==2 and len(shared[0]&shared[1])==14
    print('complete search: triples, old catalog gone, states, blocked by quartet flag',
          comb(861,3),sum(total.values()),total,support)
    print('shared outgoing octets in two exceptional representatives',len(shared[0]&shared[1]))
if __name__=='__main__':verify(*sys.argv[1:])

from pathlib import Path
from collections import Counter
import sys
from screen101 import changed,edges,BASE,q
def main(folder):
    d=Path(folder)
    quads=[list(map(int,l.split())) for l in (d/'quads').read_text().splitlines()]
    js=(d/'jobs').read_text().splitlines()
    rs=(d/'reslog').read_text().splitlines()
    assert len(js)==len(rs)==2305
    by_size=Counter();weighted=Counter()
    with (d/'witnesses.tsv').open('w') as out:
        print('a','b','c','d','weight','size','incoming','mask',sep='\t',file=out)
        for job,res in zip(js,rs):
            ix,_,_,n,*r=map(int,job.split())
            i,j,k,m,*zs=map(int,res.split());assert (i,j,k,m)==(ix,0,0,n) and len(zs)==10
            a,b,c,e,weight=quads[ix]
            assert weight==n and r==list(changed(BASE+[edges[t] for t in [a,b,c,e]]))
            good=[]
            for t,z in enumerate(zs):
                if not z:continue
                size=2*(1+t%5);inc=t>=5
                assert z.bit_count()==size and all(2*((~r[x] if inc else r[x])&z).bit_count()>=size for x in range(42) if not z>>x&1)
                good.append((size,inc,z))
            size,inc,z=min(good)
            by_size[size]+=1;weighted[size]+=n
            print(a,b,c,e,n,size,int(inc),z,sep='\t',file=out)
    print('minimum reserve size by representative',sorted(by_size.items()),'weighted',sorted(weighted.items()))
if __name__=='__main__':main(sys.argv[1])

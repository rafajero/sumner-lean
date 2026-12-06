"""Classify viable fourth moves from every R98 triple clearing the original catalogue.
Supply the compiled R98 reserve98 and absence98 executables as arguments."""
from screen100 import *
import subprocess,itertools

def masks(r,es,exe):
    data=' '.join(map(str,[0,0,0,1,*r]))+'\n'
    values=list(map(int,subprocess.check_output([exe],input=data,text=True).split()[4:]))
    assert len(values)==10
    for i,z in enumerate(values):
        if z:
            j=1+i%5
            assert z.bit_count()==2*j
            assert all(((~r[x] if i>=5 else r[x])&z).bit_count()>=j for x in q.bits(q.V^z))
    return values

def critical(r,z,inc):
    edgeset=set()
    for x in q.bits(q.V^z):
        supp=(~r[x] if inc else r[x])&z
        if 2*supp.bit_count()==z.bit_count():
            edgeset.update(tuple(sorted((x,y))) for y in q.bits(supp))
    return edgeset

def example(exe,independent):
    es=[(0,10),(3,17),(5,9),(9,10)]
    for t in itertools.combinations(es,3):
        r=changed(BASE+list(t))
        z=masks(r,t,exe);assert any(z)
        print('predecessor',t,'reserve masks',z)
    r=changed(BASE+es)
    assert valid(r) and not any(masks(r,es,exe)) and q.classify(r)=='repair 1'
    data=' '.join(map(str,[0,0,0,1,*r]))+'\n'
    subprocess.run([independent],input=data,text=True,check=True)
    print('outside example verified',es)
def run(exe):
    path=Path(__file__).resolve().parents[1]/'98'/'candidates.tsv'
    counts=Counter()
    for row in csv.DictReader(path.open(),delimiter='\t'):
        es=[edges[int(row['arc'+str(i)])] for i in (1,2,3)]
        r=changed(BASE+es)
        if not spine(r,H):continue # Reversals must be distinct
        zs=([int(row[k]) for k in row if k.startswith(('out','in'))] if row['Q']=='0' else masks(r,es,exe))
        possible=set(edges)-set(es)
        if row['Q']=='1':possible &= critical(r,q.mask([2,5,9,20]),True)
        for i,z in enumerate(zs):
            if z:possible &= critical(r,z,i>=5)
        for e in sorted(possible):
            rr=changed(BASE+es+[e])
            if not valid(rr):continue
            counts['valid after filtering']+=1
            if q.classify(rr)!='blocked':continue
            counts['blocked after filtering']+=1
            if not any(masks(rr,es+[e],exe)):
                counts['residual']+=1
                print('residual',es,e,flush=True)
    print('all R98 catalogue-clearing predecessor representatives',counts)
if __name__=='__main__':
    example(*sys.argv[1:3])
    run(sys.argv[1])

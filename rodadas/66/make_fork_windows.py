"""Generate and independently check the finite windows in the three-leaf proof."""
import argparse, ast, csv, re, sys
from pathlib import Path
from collections import defaultdict
from functools import cache
from io import StringIO
HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / '62'))
from certificates import Certificates
from screen import canonical, graph, sites, tree, template, add, quick, file_text, vector
from same_score import high_pair
from second_pivot import structural
from special_proofs import emit_high, emit_second
from archive import catalogue

@cache
def archive():
    data = catalogue().copy()
    base = HERE.parent/'62'
    texts = [p.read_text() for p in sorted(base.glob('Sumner_SingleLayer*.lean'))]
    graphs = {}
    for text in texts:
        for symbol,n,edges in re.findall(r'^def (\w+) : Edges (\d+) := (\[[^\n]*\])$',text,re.M):
            graphs[symbol] = graph(range(int(n)),ast.literal_eval(edges))
    for text in texts:
        for name,symbol,value in re.findall(r'^theorem (\w+) : Universal \(edge (\w+)\) (\d+) :=',text,re.M):
            if symbol not in graphs: continue
            shape,order,flip=canonical(graphs[symbol])
            item=(int(value),'SingleBranchCases.'+symbol,'SingleBranchCases.'+name,order,flip,'Sumner_SingleBranchCases')
            if shape not in data or item[0]<data[shape][0]: data[shape]=item
    return data

def instances():
    bounds=list(csv.DictReader((HERE.parent/'62'/'sites.csv').open()))
    for i,(_,row,p,b) in enumerate(k for k in sites() if k[0]==3):
        labels,F,root,leaves=template(row,p,b)
        B=int(bounds[i]['B'])
        for s in (0,1):
            for t in range((B-14)//2):
                f=len(labels)
                # Coordinates: branch 0..11, pivot 12, forward leaves, then centre and tips.
                c=f+1+t
                arcs=list(F[1])+[(f,root[0])]+[(f,f+1+j) for j in range(t)]+[(c,f)]
                arcs+= [(c,c+j) if s else (c+j,c) for j in (1,2)]
                T=graph(range(f+4+t),arcs)
                yield i,s,t,B,T

def produce(write):
    older=archive()
    known={k:v[:5] for k,v in older.items()}
    owner={v[2].split('.')[0]:v[5] for v in older.values()}
    mod_by_symbol={v[2]:v[5] for v in older.values()}
    # A small independent module per group allows parallel elaboration.
    batch_size=14
    needed={}; records=[]
    inputs=list(instances())
    for i,s,t,B,T in inputs:
        shape=canonical(T)[0]
        if shape not in needed: needed[shape]=T
    def save(name,data):
        p=HERE/name
        if write:p.write_text(data)
        elif p.read_text()!=data:raise ValueError(name)
    copies={}
    for group in range((len(needed)+batch_size-1)//batch_size):
        entries=list(needed.items())[group*batch_size:(group+1)*batch_size]
        w=Certificates();w.available.update(known);w.hints={};w.special={}
        namespace=f'ForkWindow{group:02d}'
        imports={'Sumner_EqualScore'}
        for j,(shape,T) in enumerate(entries):
            M=2*len(T[0])-2
            key,o,fl=canonical(T)
            found=w.available.get(key)
            if found and found[0]<=M: mode='previous'
            else:
                found=None
                for cap in (12,13,14):
                    method=quick(T,M,cap)[0]
                    if method:
                        found=w.witness(T,M,cap);mode=method;break
                    if high_pair(T,M,cap):
                        g=w.declare(T);h='fixed'+str(j);emit_high(w,T,M,h,cap)
                        found=(M,g,h,o,fl);mode='equal';break
                if not found:
                    plan=structural(T,M)
                    if not plan:raise ValueError((shape,M))
                    g=w.declare(T);h='fixed'+str(j);emit_second(w,T,M,h,plan)
                    found=(M,g,h,o,fl);mode='prune'
            K,g,h,order,flip=found
            original=w.declare(T)
            ix=dict(zip(o,order))
            target=f'case{j}'
            w.put(f'theorem {target} : Universal (edge {original}) {M} :=',
                  f'  LeafCertificates.relabel {original} {g} {vector(ix[z] for z in T[0])} {str(flip!=fl).lower()}',
                  f'    (by decide) (by decide) (by exact @{h}) (by decide)')
            copies[shape]=(namespace,original,target,T,mode)
        source='\n'.join(w.blocks)
        for sym in set(re.findall(r'\b(\w+\.\w+)\b',source)):
            if sym in mod_by_symbol:imports.add(mod_by_symbol[sym])
        save('Sumner_'+namespace+'.lean', file_text(sorted(imports),namespace,w.blocks))
    data=StringIO();wr=csv.writer(data,lineterminator='\n')
    wr.writerow(['index','outward_fork','t','branch_bound','module','graph','proof','coordinate_map','reverse','method'])
    for i,s,t,B,T in inputs:
        key,order,fl=canonical(T)
        ns,g,h,H,method=copies[key]
        _,prev,rev=canonical(H); m=dict(zip(order,prev))
        wr.writerow([i,s,t,B,ns,g,h,' '.join(str(m[z]) for z in T[0]),int(rev!=fl),method])
    save('finite_windows.csv',data.getvalue())
    print(f'{len(inputs)} finite windows, {len(needed)} distinct trees up to reversal, {(len(needed)+batch_size-1)//batch_size} independent modules.',flush=True)

if __name__=='__main__':
    ap=argparse.ArgumentParser(description=__doc__);ap.add_argument('--write',action='store_true')
    produce(ap.parse_args().write)

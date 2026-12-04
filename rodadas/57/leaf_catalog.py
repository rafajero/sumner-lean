"""Canonical labelled-forest transport and shared input for rounds 57–60."""
import ast
import json
import re
import sys
from pathlib import Path
from functools import cache
HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / '52'))
from make_pilot import tree
from port_search import bound, components, graph, merged, normalized, split_at
from port_emit import Writer, vector

def records():
    rows = (HERE.parent/'53'/'records.jsonl').read_text().splitlines()
    for i, line in enumerate(rows):
        row = json.loads(line)
        if row['id'] not in {'c16-028385219','c16-223998902'}:
            yield i, row, tree(row)

def delete(t,p):
    return graph([x for x in t[0] if x!=p], [(u,v) for u,v in t[1] if p not in (u,v)])

def nbr(t,p,b):
    return sorted(v if u==p else u for u,v in t[1] if (v==p if b else u==p))

def pure(t):
    for p in t[0]:
        left,right=nbr(t,p,True),nbr(t,p,False)
        if not (left and right):
            yield p,bool(left),left+right

def add(t,p,b,r):
    n=len(t[0])
    return graph(range(n+r),t[1]+tuple((p,n+j) if b else (n+j,p) for j in range(r)))

@cache
def canonical(t):
    def oriented(arcs):
        adj={v:[] for v in t[0]}
        for u,v in arcs:
            adj[u].append((v,'+'));adj[v].append((u,'-'))
        def rooted(v,parent):
            limbs=sorted((a,*rooted(w,v)) for w,a in adj[v] if w!=parent)
            return '('+''.join(a+k for a,k,_ in limbs)+')',(v,)+tuple(x for _,_,o in limbs for x in o)
        parts=sorted(min(rooted(v,None) for v in comp[0]) for comp in components(t))
        return ''.join(k for k,_ in parts),tuple(x for _,o in parts for x in o)
    a,pa=oriented(t[1]); b,pb=oriented(tuple((v,u) for u,v in t[1]))
    return (a,pa,False) if a<=b else (b,pb,True)

@cache
def external():
    idx={}
    for directory,pat in [('52','Sumner_PortPilotPieces.lean'),('53','Sumner_PortCases*.lean')]:
        texts='\n'.join(p.read_text() for p in sorted((HERE.parent/directory).glob(pat)))
        space=re.search(r'namespace SumnerLocal.ThreeArmBounds.Pivot\.(\w+)',texts)[1]
        defs={g:graph(range(int(n)),ast.literal_eval(arcs)) for g,n,arcs in re.findall(r'^def (g\d+) : Edges (\d+) := (\[[^\n]*\])$',texts,re.M)}
        for proof,g,c in re.findall(r'^theorem (\w+) : Universal \(edge (g\d+)\) (\d+) :=',texts,re.M):
            t=defs[g];k,o,b=canonical(t);c=int(c)
            if k not in idx or c<idx[k][0]:idx[k]=(c,space+'.'+g,space+'.'+proof,o,b)
    return idx

class Reuse(Writer):
    def __init__(self):
        super().__init__()
        self.available=external().copy()

    @cache
    def prove(self,t):
        k,o,b=canonical(t); M=bound(t)
        if k in self.available and self.available[k][0]<=M:
            B,G,h,order,flip=self.available[k]
            g=self.declare(t)
            if G==g:return h
            f=dict(zip(o,order)); vec=vector([f[v] for v in t[0]])
            name='bound'+g
            self.put(f'theorem {name} : Universal (edge {g}) {M} :=',
                     f'  LeafCertificates.relabel {g} {G} {vec} {str(b!=flip).lower()} (by decide) (by decide) (by exact @{h}) (by decide)')
        else:
            name=super().prove(t);g=self.declare(t)
        self.available[k]=(M,g,name,o,b)
        return name

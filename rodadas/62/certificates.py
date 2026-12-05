"""Shared finite proof bank. Coordinates and reversing maps are checked in Lean."""
from screen import *
from collections import defaultdict
import ast,re
from leaf_catalog import external
from pruned_search import path_proof
from make_short_gaps import certify

@cache
def bank():
    index=external().copy()
    groups=defaultdict(list)
    for folder,pattern in [('61','Sumner_PendantPieces*.lean'),('61','Sumner_PendantCorners*.lean')]:
        for p in sorted((HERE.parent/folder).glob(pattern)):
            s=p.read_text()
            ns=re.search(r'namespace SumnerLocal.ThreeArmBounds.Pivot\.(\w+)',s)[1]
            groups[ns].append(s)
    for ns,parts in groups.items():
        s='\n'.join(parts)
        defs={g:graph(range(int(n)),ast.literal_eval(edges)) for g,n,edges in re.findall(r'^def (g\d+) : Edges (\d+) := (\[[^\n]*\])$',s,re.M)}
        for proof,g,M in re.findall(r'^theorem (\w+) : Universal \(edge (g\d+)\) (\d+) :=',s,re.M):
            key,order,flip=canonical(defs[g]);M=int(M)
            if key not in index or M<index[key][0]:
                index[key]=(M,ns+'.'+g,ns+'.'+proof,order,flip)
    return index

class Certificates(Reuse):
    def __init__(self):
        super().__init__()
        self.available=bank().copy()
        self.fixed_cache={}
        self.special={(r["shape"],int(r["bound"])):r["method"] for r in csv.DictReader((HERE/"special.csv").open())} if (HERE/"special.csv").is_file() else {}
        self.hints={(q["shape"],int(q["bound"])):int(q["limit"]) for q in csv.DictReader((HERE/"limits.csv").open())} if (HERE/"limits.csv").is_file() else {}

    def witness(self,T,M,cap=12):
        key,order,canonical_flip=canonical(T)
        if key in self.available and self.available[key][0]<=M:
            return self.available[key]
        if (key,M,cap) in self.fixed_cache:return self.fixed_cache[key,M,cap]
        G=self.declare(T);name='target'+G+'at'+str(M)
        cap=self.hints.get((key,M),cap)
        kind,proof=quick(T,M,cap)
        if (key,M) in self.special and not kind:
            from special_proofs import emit_high,emit_second
            if self.special[key,M]=='pair':emit_high(self,T,M,name,12)
            else:emit_second(self,T,M,name)
        elif kind=='path':
            assert path_proof(self,T,M,name)
        elif kind=='one':
            i,a,b=proof
            q=self.pivot(T,i)
            self.put(f'theorem {name} : Universal (edge {G}) {M} := by',
                     f'  intro V _ R law room; exact single {q} R law (by change {degree_cut(a,b)}≤_; omega)')
        elif kind=='window':
            a,b,roots=proof
            rs=rule_list([self.pivot(T,i) for i in roots],'Rule',G)
            self.put(f'theorem {name} : Universal (edge {G}) {M} :=',
                     f'  by_window {rs} {M} {a} {b} (by decide) (by decide)')
        elif kind=='cross':
            self.put(f'theorem {name} : Universal (edge {G}) {M} :=',*['  '+s for s in self.cross(T,M,proof)])
        elif kind=='growth':
            # growth() normally reoptimizes every large connected component. Keep
            # precisely the bounded rules that justified the finite score interval.
            flip,lo,hi,(root,steps)=proof
            from pruned_search import finite_root
            H=graph(T[0],[(v,u) for u,v in T[1]]) if flip else T
            g=self.declare(H); gr=name+'grade'; mid=name+'mid'
            self.put(f'def {gr} : Fin {len(T[0])} → ℕ := '+vector(M//2 if v==root else 0 for v in T[0]))
            S=graph(range(1),[]);sg=self.declare(S);sh=self.prove(S)
            self.put(f'theorem {mid} : PortOrder.Middle (edge {g}) {M} {lo} {hi} := by',
                     '  intro R ht deg',f'  apply ScoreSeed.run (edge {g}) {gr} {M} {lo} {hi} '+finite_root(root),
                     '    '+lean_list([f'({v},{u},{str(b).lower()},0)' for v,u,b,_ in steps])+' (by decide) R ht deg',
                     f'  exact ScoreSeed.start (edge {g}) (edge {sg}) {gr} '+finite_root(root)+' '+vector([0]*len(T[0])),
                     f'    1 {M//2} {hi} (by exact @{sh}) (by decide) (by decide) (by decide)',
                     '    R ht (fun v => (deg v).2) (by decide) (by decide)')
            roots,needs,_=requirements(T,cap)
            l,h=(M-1-hi,M-1-lo) if flip else (lo,hi)
            which=choose_single(needs,M,[s for s in range(M) if not l<=s<=h])
            rs=rule_list([self.pivot(T,roots[i]) for i in which],'Rule',G)
            mm=f'(PortOrder.turn_middle (D:=edge {G}) (E:=edge {g}) (by decide) {mid} (by decide))' if flip else mid
            self.put(f'theorem {name} : Universal (edge {G}) {M} :=',
                     f'  ScoreSeed.by_scores {rs} {M} {l} {h} (by decide) {mm}')
        elif len(T[0])<=18:
            # Exact search includes pivots with larger branches.
            hit=certify(self,T,M,G+'at'+str(M))
            if hit: G,name=hit
            else:
                self.fixed_cache[key,M,cap]=None
                return None
        else:
            self.fixed_cache[key,M,cap]=None
            return None
        item=(M,G,name,order,canonical_flip)
        self.available[key]=item
        return item

    def mapping(self,T,w):
        K,G,h,old,flip=w
        _,order,rev=canonical(T)
        return K,G,h,dict(zip(order,old)),rev!=flip

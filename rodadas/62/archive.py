"""Index older Lean statements with explicit labelled arc lists."""
import re,ast
from collections import defaultdict
from screen import HERE,canonical,graph
from functools import cache
@cache
def catalogue():
    groups=defaultdict(list)
    for rounddir in sorted(HERE.parent.iterdir()):
        if not rounddir.name.isdigit() or not 41<=int(rounddir.name)<=61:continue
        for f in sorted(rounddir.glob('Sumner_*.lean')):
            s=f.read_text();ns=re.search(r'^namespace SumnerLocal\.ThreeArmBounds\.Pivot\.(\w+)\s*$',s,re.M)
            if ns and re.search(r'^(?:def g\d+ : Edges|theorem \w+ : Universal \(edge g\d+\))',s,re.M):groups[ns[1]].append((f.stem,s))
    bank={}
    for ns,mods in groups.items():
        defs={}
        for _,s in mods:
            for n,v,ed in re.findall(r'^def (g\d+) : Edges (\d+) := (\[[^\n]*\])$',s,re.M):
                T=graph(range(int(v)),ast.literal_eval(ed))
                if n in defs:assert defs[n]==T
                defs[n]=T
        for mod,s in mods:
            for th,g,b in re.findall(r'^theorem (\w+) : Universal \(edge (g\d+)\) (\d+) :=',s,re.M):
                if g not in defs:continue
                k,order,flip=canonical(defs[g]);v=(int(b),ns+'.'+g,ns+'.'+th,order,flip,mod)
                if k not in bank or v[0]<bank[k][0]:bank[k]=v
    return bank

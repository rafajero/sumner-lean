"""Reuse round-57 forest theorems, trim dead declarations and expose the import DAG."""
import ast,re
from pathlib import Path
from leaf_catalog import HERE as SEEDS,canonical,graph
from port_emit import vector,file_text
from batches import HEADER,NAME,TOKEN,regroup

def pack(files):
    defs={};owners={};sources=[]
    for p in sorted(SEEDS.glob('Sumner_PureSites*.lean')):
        s=p.read_text()
        for n,k,e in re.findall(r'^def (g\d+) : Edges (\d+) := (\[[^\n]*\])$',s,re.M):
            defs[n]=graph(range(int(k)),ast.literal_eval(e));owners[n]=p.stem
        sources.append((p,s))
    ext={}
    for p,s in sources:
        for h,g,B in re.findall(r'^theorem (boundg\d+) : Universal \(edge (g\d+)\) (\d+) :=',s,re.M):
            k,o,rev=canonical(defs[g]);B=int(B);owners[h]=p.stem
            if k not in ext or B<ext[k][0]:ext[k]=(B,g,h,o,rev)
    pre='Sumner_ShortGaps';final=pre+'All.lean';srcfiles=sorted(f for f in files if re.fullmatch(pre+r'\d+\.lean',f))
    defs={};blocks={}
    for f in srcfiles:
        raw=files[f].split(HEADER,1)[1].rsplit('\n\nend ',1)[0]
        for block in raw.split('\n\n'):
            name=NAME.match(block)[1]
            m=re.match(r'^def (g\d+) : Edges (\d+) := (\[[^\n]*\])$',block)
            if m:defs[name]=graph(range(int(m[2])),ast.literal_eval(m[3]))
            m=re.match(r'^theorem boundg\d+ : Universal \(edge (g\d+)\) (\d+) :=',block)
            if m and name.startswith('boundg'):
                g=m[1];B=int(m[2]);k,o,rev=canonical(defs[g])
                if k in ext and ext[k][0]<=B:
                    _,h,proof,order,rev0=ext[k];rename=dict(zip(o,order))
                    v=vector(rename[j] for j in defs[g][0])
                    block=(f'theorem {name} : Universal (edge {g}) {B} :=\n'
                        f'  LeafCertificates.relabel {g} PureSites.{h} {v} {str(rev!=rev0).lower()} '
                        f'(by decide) (by decide) (by exact @PureSites.{proof}) (by decide)')
            blocks[name]=block
    live=set()
    def keep(n):
        if n in live:return
        live.add(n)
        for dep in set(TOKEN.findall(blocks[n]))&blocks.keys():keep(dep)
    for n in blocks:
        if n.startswith('gap'):keep(n)
    result={k:v for k,v in files.items() if k not in srcfiles}
    result[pre+'01.lean']=file_text(['Sumner_LeafGap'],'ShortGaps',[b for n,b in blocks.items() if n in live])
    result[final]=re.sub(r'^import Sumner_ShortGaps\d+\n','import Sumner_ShortGaps01\n',result[final],count=1)
    result=regroup(result,pre,final,'ShortGaps',['Sumner_LeafGap'],0,240)
    for k,v in list(result.items()):
        if 'Layer' in k:
            imports=sorted({owners[name] for name in re.findall(r'\bPureSites\.(\w+)',v)})
            result[k]=''.join('import '+im+'\n' for im in imports)+v
    result=split_large_levels(result)
    print('Proof declarations retained',len(live),'of',len(blocks),' Lean files',sum(k.endswith('.lean') for k in result),flush=True)
    return result

def split_large_levels(files):
    """A layer has no internal dependencies. Keep its public import name and
    compile the independent proof blocks in smaller groups."""
    result=dict(files)
    for filename,s in files.items():
        hit=re.fullmatch(r'(Sumner_ShortGapsLayer(\d+)x\d+)\.lean',filename)
        if not hit or int(hit[2])<5:continue
        blocks=s.split(HEADER,1)[1].rsplit('\n\nend ',1)[0].split('\n\n')
        if len(blocks)<=30:continue
        imports=[line[7:] for line in s.split('\n\n',1)[0].splitlines()]
        pieces=[]
        for start in range(0,len(blocks),26):
            name=hit[1]+'Part'+str(start//26+1).zfill(2)
            pieces.append(name)
            result[name+'.lean']=file_text(imports,'ShortGaps',blocks[start:start+26])
        result[filename]='\n'.join('import '+name for name in pieces)+'\n'
    return result

"""Emit the anchored, equal-score proof for each successful site."""
from paired_screen import *
from certificates import Certificates,file_text
from special_proofs import emit_pair
from screen import lean_list
def generate():
    w=Certificates();mods=[];terms=[];files={};entries=[]
    for i,(a,row,p,b,x,cap,(inc,one,pair),ess) in enumerate(scan()):
        T=tree(row);name='case'+str(i);ns='RootedPairs'+str(i//16).zfill(2)
        G,_=emit_pair(w,T,30,name,inc,one,pair)
        entries.append(f'⟨"{row["id"]}",{ns}.{G},{p},{x},{str(bool(b)).lower()},by exact @{ns}.{name}⟩')
        if i%16==15 or i==78:
            mod='Sumner_'+ns;mods.append(mod)
            files[mod+'.lean']=file_text(['Sumner_EqualScore'],ns,w.blocks)
            w=Certificates()
    assert len(entries)==79
    files['Sumner_RootedPairs.lean']=file_text(mods+['Sumner_MarkedCases'],'RootedPairs',[
        'structure Entry where\n  id : String\n  G : Edges 16\n  pivot : Fin 16\n  root : Fin 16\n  outgoing : Bool\n  certified : Universal (edge G) 30',
        *['noncomputable def site'+str(i)+' : Entry := '+e for i,e in enumerate(entries)],
        'noncomputable def catalog : List Entry := '+lean_list('site'+str(i) for i in range(len(entries))),
        'theorem all_79 (i : Fin 79) : Universal (edge (catalog.get i).G) 30 := (catalog.get i).certified'])
    return files
if __name__=='__main__':
    for n,s in generate().items():
        p=HERE/n
        if '--write' in sys.argv:p.write_text(s)
        else:assert p.read_text()==s

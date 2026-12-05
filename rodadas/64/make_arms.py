"""Choose all three original same-side leaves at each of the 121 sites."""
import re
import sys
from pathlib import Path
HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent/'62'))
from screen import canonical,graph,sites,template,tree,file_text,vector,lean_list
def check_arm_shapes(original, pivot, outward, leaves, branch_root):
    """Reconstruct each unextended arm directly on the original 16 labels."""
    labels, entries = original
    edges = set(entries)
    assert len(edges) == 15 and len(labels) == 16
    shapes = []
    for u in leaves:
        for v in leaves:
            if u == v:
                continue
            remaining, = set(leaves) - {u, v}
            old = (v, pivot) if outward else (pivot, v)
            keep = (u, pivot) if outward else (pivot, u)
            for new in ((u, v), (v, u)):
                changed = (edges - {old}) | {new}
                assert edges - changed == {old} and changed - edges == {new}
                assert keep in changed and len(changed) == 15
                adj = {z: set() for z in labels}
                for a, b in changed:
                    adj[a].add(b)
                    adj[b].add(a)
                assert adj[pivot] == {remaining, u, branch_root}
                assert adj[v] == {u} and adj[u] == {pivot, v} and adj[remaining] == {pivot}
                reached, pending = set(), [branch_root]
                while pending:
                    z = pending.pop()
                    if z not in reached:
                        reached.add(z)
                        pending.extend(adj[z] - {pivot} - reached)
                assert reached == set(labels) - {pivot, u, v, remaining}
                shapes.append(canonical(graph(labels, changed))[0])
    return shapes


def generate():
    rows=[z for z in sites() if z[0]==3]
    assert len(rows)==121
    # Read the exact edge-list symbols used by the catalogue. The leaves
    # themselves are independently obtained from the external source tree.
    graphs={};records={}
    for path in (HERE.parent/'62').glob('Sumner_SingleLayer*.lean'):
        text=path.read_text()
        for name in re.findall(r'^def (\w+) : Edges 16 :=',text,re.M):
            graphs[name]=path.stem
        for i,ident,g,piv,out,cap in re.findall(r'noncomputable def s(\d+) : SingleCatalog.Site :=\n  ⟨"([^"]+)",(\w+),(\d+),(true|false),s\d+cost,(\d+),',text):
            records[int(i)]=ident,g,int(piv),out,int(cap)
    marks=['''def leafOn (G : Edges 16) (p : Fin 16) (outgoing : Bool) (v : Fin 16) : Bool :=
  let e := if outgoing then (v,p) else (p,v)
  decide (v≠p) && G.contains e &&
    G.all (fun z => (z.1 != v && z.2 != v) || z == e)''',
    '''structure Marks (G : Edges 16) (p : Fin 16) (outgoing : Bool) where
  leaves : Fin 3 → Fin 16
  inj : Function.Injective leaves
  apart : ∀ i,p ≠ leaves i
  pendant : ∀ i,leafOn G p outgoing (leaves i)=true
  swap : ∀ i j,G.all (fun e => decide
    (edge G (Equiv.swap (leaves i) (leaves j) e.1) (Equiv.swap (leaves i) (leaves j) e.2)))=true''']
    decls=['''structure Choice where
  site : SingleCatalog.Site
  data : TwinLeaves.Marks site.G site.p site.outgoing''']
    imports={'Sumner_TwinArm'}
    checked=0
    original_shapes, arm_shapes, strong_shapes = set(), set(), set()
    for i,(_,row,p,b) in enumerate(rows):
        labels,_,roots,leaves=template(row,p,b)
        original = tree(row)
        shapes = check_arm_shapes(original,p,b,leaves,labels[roots[0]])
        checked += len(shapes)
        original_shapes.add(canonical(original)[0])
        arm_shapes.update(shapes)
        ident,g,piv,out,cap=records[i]
        if cap == 0:
            strong_shapes.update(shapes)
        assert (row['id'],p,bool(b)) == (ident,piv,out=='true')
        imports.add(graphs[g])
        marks.append(f'noncomputable def m{i} : Marks SingleBranchCases.{g} {p} {out} :=\n  ⟨{vector(leaves)},by decide,by decide,by decide,by decide⟩')
        decls.append(f'noncomputable def a{i} : Choice := ⟨SingleBranchCases.s{i},TwinLeaves.m{i}⟩')
    assert checked==1452
    assert (len(original_shapes),len(arm_shapes),len(strong_shapes)) == (95,204,122)
    assert original_shapes.isdisjoint(arm_shapes)
    decls+=['noncomputable def catalog : List Choice := '+lean_list(f'a{i}' for i in range(121)),
    'theorem same_sites : catalog.map Choice.site=SingleBranchCases.catalog := rfl',
    '''theorem at_cost (i : Fin 121) (u v : Fin 3) (distinct : u≠v) (direction : Bool) (r t : ℕ) :
    let c := catalog.get i
    Universal (PendantPivot.Growth (TwinArm.Arm (edge c.site.G) c.site.p (c.data.leaves u) (c.data.leaves v) direction)
      c.site.p c.site.outgoing r t) (29+2*r+2*t+c.site.cost r t) := by
  let c := catalog.get i
  exact @TwinArm.labelled 16 c.site.G c.site.p (c.data.leaves u) (c.data.leaves v) (fun eq => distinct (c.data.inj eq))
    (c.data.apart u) (c.data.apart v) (c.data.swap u v) c.site.outgoing direction r t _ (by intro V _ R law room; exact c.site.proved r t R law room)''',
    '''theorem ordinary (i : Fin 121) (u v : Fin 3) (distinct : u≠v) (direction : Bool) (r t : ℕ) :
    let c := catalog.get i
    Universal (PendantPivot.Growth (TwinArm.Arm (edge c.site.G) c.site.p (c.data.leaves u) (c.data.leaves v) direction)
      c.site.p c.site.outgoing r t) (30+2*r+2*t) := by
  have cap : ∀ j : Fin 121,(catalog.get j).site.cap≤1 := by decide
  dsimp only
  intro V _ R ht size
  exact at_cost i u v distinct direction r t R ht (by
    have := (catalog.get i).site.bounded r t; have := cap i; omega)''',
    '''theorem strong (i : Fin 121) (h : (catalog.get i).site.cap=0)
    (u v : Fin 3) (distinct : u≠v) (direction : Bool) (r t : ℕ) :
    let c := catalog.get i
    Universal (PendantPivot.Growth (TwinArm.Arm (edge c.site.G) c.site.p (c.data.leaves u) (c.data.leaves v) direction)
      c.site.p c.site.outgoing r t) (29+2*r+2*t) := by
  dsimp only
  intro V _ R ht size
  exact at_cost i u v distinct direction r t R ht (by have := (catalog.get i).site.bounded r t; omega)''']
    return {'Sumner_TwinLeaves.lean':file_text(sorted(imports),'TwinLeaves',marks),
            'Sumner_TwinSites.lean':file_text(['Sumner_TwinLeaves','Sumner_SingleBranchCases'],'TwinSites',decls)}
if __name__=='__main__':
    for name,text in generate().items():
        path=HERE/name
        if '--write' in sys.argv:
            if not path.exists() or path.read_text()!=text:path.write_text(text)
        else:assert path.read_text()==text

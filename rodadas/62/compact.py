"""Deduplicate generated Lean declarations and rebuild only their true dependencies."""
import sys,re,csv,argparse,hashlib,ast
from collections import defaultdict
from pathlib import Path
from screen import HERE,file_text,lean_list,sites,canonical,graph,vector
from archive import catalogue
from batches import NAME,TOKEN,HEADER
from make_families import table

# Stable first declarations of noninitial files in each proof layer. These
# boundaries keep independent modules reusable when arithmetic tactics change.
CUTS = set(('''
c4ddeab5ec406664f c39ba9cb734630c30 c1e6e80b498492650 c64d6a31b82f3053d
c67c7c4c61cbd6976 ca25d4a285541d32b c5f315c32584dcf70 c261ef798f2675bc6
c2c72351780c25c00 ce8bea285573c14b6 cc654af77302828b4 c91d412125e110297
s106coreCost cd6b3bea3e63dab15 ceba11da9a65d539d c742f425e08cb7261
c860c5f6fd020492f cacc4b964d8db0c48 c0997886808ad09a6 cb832ed7428c4ceab
cbebb9a7a7fda8289 c5dd189a184ab35f3 c5737def88ab4365f cb96737e11a99be29
c04f35a1cb2ee217b c6369105962725644 c4dd0d28d170558dd c5e44961ea6a3544a
c972546d87bcfab2a c094d8decb21b99bd c9ff6e435b3251920 ca94efde2bd14b8cd
c87b8c6e3ebc51495 c337fabe546576966 cc75e6e0d77e4ed0d c7de5aa66c3703eb0
c66ccada0c149400e c355f2fdfb5704a0a ce20f3015ec2d3b49 c0eee76c05db4f718
c737b7c4883e7b07a cc3c68cc031bdaecb cfa9a6f42bdcb1982 c76a9c2c39615f0d4
c2c2d3d94500c3c13 c902e04839edc6d6c ca18b6039a37ef18e s109r0t0
s48r5t0 c64000d5e3dad60ff c1143765b5f0248a5 c1857f7c95c2fb611
ce30cc9d54610899f s96r0t3
''').split())

# Sites with shared late proofs stay together. The rows balance the remaining
# source sizes, so the site modules can be compiled independently of one another.
SITE_GROUPS = (
    (56,58,110,111,116,117), (53,105,106,107), (12,13,14,22,23,92,93,94),
    (97,98,99,100,101), (26,27,62,64), (25,60,113,114,119,120), (41,74,76,102),
    (16,69,70,71,95,118), (9,48,57,59,77), (5,24,61,63,65), (55,68,72,82,109),
    (0,8,28,29,34,35,79), (1,2,40,45,87,88), (17,30,31,42,43,112), (38,54,96,104),
    (3,4,15,37,44,47,89), (10,20,21,32,33,85,115), (6,7,11,39,83,84,91),
    (18,66,73,80,81,90), (19,67,78,86,103), (36,49,50,75), (46,51,52,108),
)

def chunks(source,target):
    decl={};parents={};layers={};signatures={}
    shortname=lambda key:'c'+hashlib.sha256(key.encode()).hexdigest()[:16]
    records=[];pts=[]
    for index in range(31):
        p=source/f'Sumner_SingleFamilies{index:02d}.lean'
        blocks=p.read_text().split(HEADER,1)[1].rsplit('\n\nend ',1)[0].split('\n\n')
        local={}
        for item in blocks:
            own=NAME.match(item)[1]
            rest=TOKEN.sub(lambda m:local.get(m[1],m[1]),item[NAME.match(item).end():])
            prefix=item[:NAME.match(item).start(1)]
            body=prefix+'SELF'+rest
            simple=re.match(r'theorem SELF : Universal \(edge (\w+)\) (\d+) :=',body)
            key=simple[0] if simple else body
            name=own if re.fullmatch(r's\d+(?:\w*)',own) else shortname(key)
            # Site records retain their human-readable labels. Names for other
            # identical statements and for identical data share a definition.
            if not re.fullmatch(r's\d+(?:\w*)',own):name=signatures.setdefault(key,name)
            if name not in decl:
                dep=set(TOKEN.findall(rest)) & decl.keys()
                decl[name]=prefix+name+rest;parents[name]=dep;layers[name]=max((layers[d]+1 for d in dep),default=0)
            local[own]=name
        with (source/f'sites{index:02d}.csv').open() as stream:
            for row in csv.DictReader(stream):
                row['declaration']=row['declaration'].split('.')[-1];records.append(row)
        with (source/f'points{index:02d}.csv').open() as stream:pts.extend(csv.DictReader(stream))
    old=catalogue().copy();graphs={};externals={};reused=0
    for name,block in list(decl.items()):
        g=re.match(r'def (\w+) : Edges (\d+) := (\[[^\n]*\])$',block)
        if g:
            graphs[name]=graph(range(int(g[2])),ast.literal_eval(g[3]));continue
        stmt=re.match(r'theorem (\w+) : Universal \(edge (\w+)\) (\d+) :=',block)
        if not stmt or stmt[2] not in graphs:continue
        G=stmt[2];M=int(stmt[3]);T=graphs[G];key,order,flip=canonical(T)
        hit=old.get(key)
        if hit and hit[0]<=M:
            K,J,h,prev,rev,mod=hit
            if not ('LeafCertificates.relabel' in block and mod is not None and mod.startswith('Sumner_Pendant')):
                mapping=dict(zip(order,prev))
                decl[name]=stmt[0]+'\n  '+f'LeafCertificates.relabel {G} {J} {vector(mapping[i] for i in T[0])} {str(rev!=flip).lower()} (by decide) (by decide) (by exact @{h}) (by decide)'
                parents[name]={G} if mod else {G,J,h}
                if mod:externals[name]=mod
                reused+=1
        if not hit or M<hit[0]:
            old[key]=(M,G,name,order,flip,None)
    layers={}
    for name in decl:
        layers[name]=1+max((layers[d] for d in parents[name]),default=-1)
    print('Canonical certificate reuses',reused,flush=True)
    necessary=set()
    def visit(n):
        if n not in necessary:
            necessary.add(n)
            for k in parents[n]:visit(k)
    for row in records:visit(row['declaration'])
    level=defaultdict(list)
    for n in decl:
        if n in necessary:level[layers[n]].append(n)
    member={};files={}
    def emit(name,members):
        for n in members:member[n]=name
        ds={member[d] for n in members for d in parents[n]}-{name}
        ds.update(externals[n] for n in members if n in externals)
        files[name+'.lean']=file_text(sorted(ds|{'Sumner_EqualScore'}),'SingleBranchCases',[decl[n] for n in members])
    for depth,group in sorted(level.items()):
        if depth>=8:break
        pieces=[];current=[]
        for n in group:
            if n in CUTS and current:
                pieces.append(current);current=[]
            current.append(n)
        if current:pieces.append(current)
        for j,members in enumerate(pieces):
            if depth<7 or j==0:
                emit(f'Sumner_SingleLayer{depth:02d}x{j:02d}',members)
    # Propagate the terminal group of each proof back to its dependencies.
    # Only declarations supporting several groups belong in the shared module.
    late=[n for n in decl if n in necessary and n not in member]
    groups={n:set() for n in late}
    assert sorted(i for row in SITE_GROUPS for i in row)==list(range(len(records)))
    for gid,indices in enumerate(SITE_GROUPS):
        for i in indices:groups[records[i]['declaration']].add(gid)
    for n in reversed(late):
        assert groups[n]
        for d in parents[n]:
            if d in groups:groups[d].update(groups[n])
    emit('Sumner_SingleLayer08shared',[n for n in late if len(groups[n])>1])
    for gid in range(len(SITE_GROUPS)):
        emit(f'Sumner_SingleLayer09sites{gid:02d}',[n for n in late if groups[n]=={gid}])
    ends=sorted({member[r['declaration']] for r in records})
    entries=lean_list(r['declaration'] for r in records)
    # The 121 source tree/pivot pairs are deliberately retained even when isomorphic.
    count=sum(int(r['uniform_extra'])==0 for r in records)
    ordinary=sum(int(r['uniform_extra'])<=1 for r in records)
    extra=max(int(r['uniform_extra']) for r in records)
    head=['noncomputable def catalog : List SingleCatalog.Site := '+entries,
          '''theorem pointwise (i : Fin 121) (r t : ℕ) :
    Universal (PendantPivot.Growth (edge (catalog.get i).G) (catalog.get i).p (catalog.get i).outgoing r t)
      (29+2*r+2*t+(catalog.get i).cost r t) := (catalog.get i).proved r t''',
          f'''theorem uniform (i : Fin 121) (r t : ℕ) :
    Universal (PendantPivot.Growth (edge (catalog.get i).G) (catalog.get i).p (catalog.get i).outgoing r t)
      ({29+extra}+2*r+2*t) := by
  have c : ∀ j : Fin 121,(catalog.get j).cap≤{extra} := by decide
  intro V _ R ht size
  exact pointwise i r t R ht (by have := (catalog.get i).bounded r t; have := c i; omega)''',
          '''theorem strong (i : Fin 121) (hc : (catalog.get i).cap=0) (r t : ℕ) :
    Universal (PendantPivot.Growth (edge (catalog.get i).G) (catalog.get i).p (catalog.get i).outgoing r t)
      (29+2*r+2*t) := by
  intro V _ R ht size
  exact pointwise i r t R ht (by have := (catalog.get i).bounded r t; omega)''',
          f'''theorem site_counts :
    (Finset.univ.filter (fun i : Fin 121 => (catalog.get i).cap≤1)).card={ordinary} ∧
    (Finset.univ.filter (fun i : Fin 121 => (catalog.get i).cap=0)).card={count} := by decide''']
    files['Sumner_SingleBranchCases.lean']=file_text(ends,'SingleBranchCases',head)
    for filename,rows in [('sites.csv',records),('points.csv',pts)]:
        files[filename]=table(list(rows[0].keys()),[list(row.values()) for row in rows])
    print('Declarations',len(necessary),'modules',len(files)-2,'bytes',sum(len(s) for s in files.values()),'strong',count,'ordinary',ordinary,'max_extra',extra,flush=True)
    for fn,s in files.items():
        p=target/fn
        if not p.exists() or p.read_text()!=s:p.write_text(s)
if __name__=='__main__':
    ap=argparse.ArgumentParser();ap.add_argument('source',type=Path);ap.add_argument('destination',type=Path);args=ap.parse_args()
    chunks(args.source,args.destination)

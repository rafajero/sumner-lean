"""Group generated declarations by actual dependencies for concurrent Lean builds."""
import re
from collections import defaultdict
from port_emit import file_text
HEADER='set_option maxRecDepth 20000\n\n'
NAME=re.compile(r'^(?:noncomputable )?(?:theorem|def|abbrev) (\w+)')
TOKEN=re.compile(r'(?<![.\w])([A-Za-z][A-Za-z0-9_]*)')

def regroup(files, prefix, final, namespace, prior, protect=0, limit=170):
    original=sorted(n for n in files if re.fullmatch(prefix+r'\d+\.lean',n))
    prefixfiles=original[:protect]
    blocks=[]
    for f in original:
        contents=files[f].split(HEADER,1)[1].rsplit('\n\nend ',1)[0]
        blocks.extend((f,block) for block in contents.split('\n\n'))
    new={k:v for k,v in files.items() if k not in original[protect:]}
    where={}; depth={}; level=defaultdict(list); deps={}
    for filename,block in blocks:
        match=NAME.match(block)
        if not match:raise ValueError(block[:80])
        name=match[1]; parents=set(TOKEN.findall(block))&depth.keys()
        deps[name]=parents
        if filename in prefixfiles:
            depth[name]=0;where[name]=filename[:-5];continue
        d=1+max((depth[x] for x in parents),default=0)
        depth[name]=d;level[d].append((name,block))
    ends=[]
    for d,group in sorted(level.items()):
        for start in range(0,len(group),limit):
            members=group[start:start+limit]
            mod=prefix+'Layer'+f'{d:02d}x{start//limit+1:02d}'
            imports=set(where[x] for n,_ in members for x in deps[n])
            # The prefix modules still form the original chain.
            if protect:
                old=sorted(imports & {f[:-5] for f in prefixfiles})
                imports.difference_update(old);imports.update(old[-1:])
            new[mod+'.lean']=file_text(sorted(set(prior)|imports),namespace,[b for _,b in members])
            ends.append(mod);where.update({name:mod for name,_ in members})
    oldImports=files[final].split('\n\n',1)[0].splitlines()
    extra=[x.split()[1] for x in oldImports if x.split()[1]+'.lean' not in original]
    # Import only maximal modules (every other declaration is already reachable).
    allmods=set(ends)
    transit={l[7:] for mod in ends for l in new[mod+'.lean'].splitlines() if l.startswith('import ')}
    tops=sorted((allmods-transit)|set(extra))
    new[final]='\n'.join('import '+x for x in tops)+'\n\n'+files[final].split('\n\n',1)[1]
    return new

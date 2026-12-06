from after97 import *
def details(path,exe):
    blocked=[]
    for line in Path(path).read_text().splitlines():
        es=tuple(edges[int(i)] for i in line.split() if i!='pair')
        if q.classify(changed(BASE+list(es)))=='blocked':blocked.append(es)
    quartet=q.mask([2,5,9,20])
    examples=[(BASE,list(es)) for es in blocked]+[([(0,5),(14,16)],[(4,5),(0,18)])]
    common=None
    for base,es in examples:
        before=changed(base); after=changed(base+es)
        assert {(x,(~m&quartet).bit_count()) for x,m in enumerate(before)
                if not quartet>>x&1 and (~m&quartet).bit_count()<2}=={(4,1)}
        assert all(quartet>>x&1 or (~m&quartet).bit_count()>=2 for x,m in enumerate(after))
        new={z for s,z in (map(int,t.split()) for t in run(exe,after,[2]).splitlines()) if s}
        common=new if common is None else common&new
        old=catalog10(exe,base); assert all(not all(z>>x&1 or ((~m if s else m)&z).bit_count()>=5
                 for x,m in enumerate(after)) for s,z in old)
        print('reorientation',es,'new incoming quartet',list(q.bits(quartet)))
    assert common=={quartet}
    return blocked
if __name__=='__main__':details(sys.argv[1],sys.argv[2])

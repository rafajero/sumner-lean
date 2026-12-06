from verify97 import *
edges=[(i,j) for j in range(1,42) for i in range(j)]
def screen(zero_file,exe):
    cache={};counts=Counter();examples={}
    for line in Path(zero_file).read_text().splitlines():
        es=tuple(edges[int(i)] for i in line.split() if i!='pair')
        giants={x for e in es for x in e if x>=21}
        assert len(giants)<=1
        key=tuple(tuple(min(x,21) for x in e) for e in es)
        if key not in cache:
            rr=changed(BASE+list(key))
            state=q.classify(rr)
            cats=tuple(sorted(run(exe,rr,[21 if giants else -1]).split()))
            cache[key]=state,cats
        state,cats=cache[key]
        counts[len(es),state,cats]+=1
        examples.setdefault((len(es),state,cats),key)
    for k,n in sorted(counts.items()):print(k,n,examples[k])
if __name__=='__main__':screen(sys.argv[1],sys.argv[2])

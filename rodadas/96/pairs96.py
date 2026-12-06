from verify96 import *
def rotation(e,d):
    return tuple(i if i<21 else 21+(i-21+d)%21 for i in e)
def canon(es):
    return min(tuple(sorted(rotation(e,d) for e in es)) for d in range(21))
def search(catalog):
    base=critical(R,Z)
    arcs=set.union(*(critical(R,z) for z in catalog))
    reps=Counter(canon((a,b)) for a,b in combinations(sorted(arcs),2) if a in base or b in base)
    uncovered=[];hist=Counter()
    for es,mult in reps.items():
        # Only the endpoints can lose coverage. Evaluate the net effect of both flips.
        r=changed(es)
        endpoints=set(sum(es,()))
        good=[z for z in catalog if all(z>>x&1 or (r[x]&z).bit_count()>=4 for x in endpoints)]
        hist[len(good)]+=mult
        if not good:uncovered.append((es,mult,q.classify(r)))
    print('pair domain',len(arcs),sum(reps.values()),len(reps),'old survivors histogram',sorted(hist.items()))
    print('uncovered',len(uncovered),Counter({s:sum(n for _,n,k in uncovered if k==s) for _,_,s in uncovered}))
    return uncovered
if __name__=='__main__':
    import ast
    catalog=ast.literal_eval(Path(sys.argv[1]).read_text().split('all masks ')[1].splitlines()[0])
    for case in search(catalog):print('candidate',case)

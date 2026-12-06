"""Seven eligible parents with pair coverage: classify the internal reserves
of sizes four and six, and test legal endpoint choices on the R90 host."""
from itertools import combinations
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'91'))
import verify91 as prev
P=127
def mask(seq):return sum(1<<i for i in seq)
rows=[mask((i+d)%7 for d in (1,2,4)) for i in range(7)]
reserves=[z for z in range(128) if z.bit_count() in (4,6) and
          all(z>>i&1 or 2*(s&z).bit_count()>=z.bit_count() for i,s in enumerate(rows))]
choices=[s for s in range(1,128) if all(s&r for r in rows)]
kill={s:{z for z in reserves if 2*(z&s).bit_count()<z.bit_count()} for s in choices}
def solve(limit):
    def visit(uncovered,candidates,budget,path):
        if not uncovered:return path
        possible={s for s in candidates if 7-s.bit_count()<=budget and uncovered&kill[s]}
        target=min(uncovered,key=lambda z:sum(z in kill[s] for s in possible))
        options=sorted(s for s in possible if target in kill[s])
        for s in options:
            possible.remove(s)
            found=visit(uncovered-kill[s],{t for t in possible if t&s},budget-7+s.bit_count(),path+[s])
            if found:return found
    return visit(set(reserves),set(choices),limit,[])
if __name__=='__main__':
    for d in range(12,40):
        solution=solve(d)
        print('cut budget',d,'obstruction',solution,flush=True)
        if solution:
            assert sum(7-x.bit_count() for x in solution)==d
            break
    print('internally feasible reserves',len(reserves),'admissible exterior types',len(choices))
    for side in (0,1):
        parents=list(range(4,42,6)) if side==0 else list(range(0,42,6))
        fixeds=list(range(0,42,6)) if side==0 else list(range(4,42,6))
        adj=lambda x,g:prev.arc(x,g) if side==0 else prev.arc(g,x)
        capacity=max(sum(adj(x,g) for g in parents) for x in range(42))
        allc=[];rep=None
        for fixed in fixeds:
            best=0
            for x in range(42):
                avail=[g for g in parents if adj(x,g) and g!=fixed]
                if len(avail)!=capacity or x==fixed:continue
                ps,qs=(avail,[fixed]) if side==0 else ([fixed],avail)
                interior=prev.spine(ps,qs)
                if interior is None:continue
                for p in ps:
                    for q in qs:
                        h=[p,*interior,q];prev.check(h)
                        a,b,u=prev.scores(p,q,set(h))
                        assert (a>=10 if side==0 else b>=10)
                best=len(avail);rep=(fixed,avail,interior);break
            allc.append(best)
        print('side',side,'cut',sum(prev.arc(i,j) for i in parents for j in set(range(42))-set(parents)),'capacity',capacity,'attained',allc,'last certificate',rep,flush=True)

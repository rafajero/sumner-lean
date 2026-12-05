"""Check common rooted witnesses with at most two auxiliary neighbours at the branch root."""
import sys,csv
from pathlib import Path
HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent/'62'))
from screen import sites,template,add,bound,quick,canonical,graph
from functools import cache

def witnesses():
    for a,row,p,b in sites():
        _,F,[x],_=template(row,p,b)
        incoming=[u for u,v in F[1] if v==x];outgoing=[v for u,v in F[1] if u==x]
        f=len(F[0])
        for di in range(3):
            for do in range(3-di):
                K=add(add(F,x,False,di),x,True,do)
                inc=incoming+list(range(f,f+di));out=outgoing+list(range(f+di,f+di+do))
                if len(inc)<a:continue
                cells=[(r,t) for r in range(len(inc)-a+1) for t in range(len(out)+1)
                       if max(0,a+r-len(incoming))==di and max(0,t-len(outgoing))==do]
                if cells:yield a,row,p,b,F,x,K,inc,out,cells

@cache
def seek(K,lo,hi):
    size=len(K[0])
    lower=max([size]+[2*max(sum(u==v for u,_ in K[1]),sum(w==v for _,w in K[1])) for v in K[0]])
    if hi<lower:return None
    if size<=14:
        B=bound(K)
        if B<=hi:return B,'recursive'
    for M in range(max(lo,lower),hi+1):
        if quick(K,M)[0]:return M,'local'
    return None

def positive():
    for a,row,p,b,F,x,K,inc,out,cells in witnesses():
        k=len(K[0]);limits=[30+2*r+2*t-k for r,t in cells]
        selected=seek(K,max(k,min(limits)-1),max(limits))
        if not selected:continue
        B,kind=selected
        for r,t in cells:
            if k+B<=30+2*r+2*t:
                yield row,p,b,a,F,x,K,inc,out,r,t,B,kind

if __name__=='__main__':
    w=csv.writer(sys.stdout,lineterminator='\n')
    w.writerow(('mat_id','pivot','outgoing','old_leaves','r','t','witness_order','witness_bound','host','method'))
    for row,p,b,a,F,x,K,inc,out,r,t,B,kind in positive():
        w.writerow((row['id'],p,b,a,r,t,len(K[0]),B,len(K[0])+B,kind));sys.stdout.flush()

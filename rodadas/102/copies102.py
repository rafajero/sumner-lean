"""Two genuine placements for the two-leaf case where no quartet exists."""
from itertools import permutations
from orient102 import matrix
t=(11,22,45,51,85,98,120)
r=matrix(t,446702)
def arrow(x,y):return bool(r[x]>>y&1)
def orientation(h):return tuple(arrow(x,y) for x,y in zip(h,h[1:]))
def free(h):return [v for v in range(14) if v not in h and arrow(h[0],v)]
def find():
    for p in range(7):
        for rest in permutations([x for x in range(14) if arrow(p,x)],5):
            h=(p,*rest);old=free(h)
            if len(old)!=1 or orientation(h)[-1]:continue
            for i in range(1,5):
                for w in range(14):
                    if w in h or arrow(p,w):continue
                    g=h[:i]+(w,)+h[i+1:]
                    if orientation(h)==orientation(g) and len(free(g))>=2:
                        return h,g,old,free(g),orientation(h)
if __name__=='__main__':print(find())

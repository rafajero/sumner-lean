"""A degree cap forces an edge joining two vertices with the same half-order score."""
from screen import *

@cache
def high_pair(T,M,cap=14,desired=None):
    if M%2 or M<4:return None
    h=M//2
    roots,reqs,plans=requirements(T,cap)
    for high_in in (True,False):
        s=h-1 if high_in else h
        outer=range(s) if high_in else range(s+1,M)
        chosen=choose_single(reqs,M,list(outer))
        if chosen is None:continue
        candidates=[q for q in plans if ok(q[3],limits(M,s,s)) and (desired is None or q[:2]==desired)]
        if candidates:
            return high_in,tuple(roots[j] for j in chosen),candidates[0]
    return None

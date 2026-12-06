from orient102 import *
def three(t,bad):
    for selected in combinations(range(7),3):
        for sites in combinations(range(7),3):
            p=mask(sites)
            if any(not p>>i&1 and (rows[i]&p).bit_count()+sum(not t[w]>>i&1 for w in selected)<3 for i in range(7)):continue
            live=bad
            for x,s in enumerate(t):
                if x in selected:continue
                d=3-(p&s).bit_count()
                if d:
                    a,b,c=(arc(x,w) for w in selected)
                    if d==1:live &= a|b|c
                    if d==2:live &= (a&b)|(a&c)|(b&c)
                    if d==3:live &= a&b&c
            bad^=live
            if not bad:return 0
    return bad
if __name__=='__main__':
    for t in classes()[1]:
        left=two(t,one(t))
        if left:
            o=(left&-left).bit_length()-1
            print(t,left.bit_count(),o,'minimum',min(k for _,k,_ in explicit(t,o)),'after3',three(t,left).bit_count())

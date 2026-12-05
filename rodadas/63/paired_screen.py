"""Test the distinguished pivot--branch-root edge of all 219 sites at order sixteen."""
from marked_screen import *
from same_score import high_pair,requirements
from screen import tree,residual_scores
def scan():
    for a,row,p,b in sites():
        T=tree(row);vs,_,root,_=template(row,p,b);x=vs[root[0]]
        edge=(p,x) if b else (x,p)
        for cap in (12,13,14):
            z=high_pair(T,30,cap,edge)
            if z:break
        if z:
            incoming,one,(u,v,order,need)=z
            _,reqs,_=requirements(T,cap)
            essential=(14 if incoming else 15) in residual_scores(30,reqs)
            yield a,row,p,b,x,cap,z,essential
def report():
    from io import StringIO
    st=StringIO();c=csv.writer(st,lineterminator='\n')
    c.writerow(('mat_id','pivot','outgoing','old_leaves','branch_root','component_limit','equal_indegrees','outer_pivots','ordered_ports','needs','score_not_covered_by_one_pivot'))
    for a,row,p,b,x,cap,(incoming,one,(u,v,order,need)),ess in scan():
        c.writerow((row['id'],p,b,a,x,cap,int(incoming),' '.join(map(str,one)),' '.join(map(str,order)),' '.join(map(str,need)),int(ess)))
    return st.getvalue()
if __name__=='__main__':
    result=report();p=HERE/'paired_sites.csv'
    if '--write' in sys.argv:p.write_text(result)
    else:assert p.read_text()==result

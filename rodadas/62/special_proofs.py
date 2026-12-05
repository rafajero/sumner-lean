"""Emit the equal-score and secondary-pivot certificates that complete the finite search."""
from screen import *
from same_score import high_pair
from second_pivot import structural

def emit_high(w,T,M,name,cap):
    G=w.declare(T);incoming,singles,pair=high_pair(T,M,cap)
    return emit_pair(w,T,M,name,incoming,singles,pair)

def emit_pair(w,T,M,name,incoming,singles,pair):
    G=w.declare(T)
    P=rule_list([w.pivot(T,i) for i in singles],'Rule',G)
    A=w.pair(T,*pair)
    w.put(f'theorem {name} : Universal (edge {G}) {M} :=',
          f'  SingleCatalog.equal_score {P} {A} {M//2} {str(incoming).lower()} (by decide) (by decide) (by decide)')
    return G,name

def emit_second(w,T,M,name,plan=None):
    if plan is None:plan=structural(T,M)
    assert plan
    (p,b,labels,F,roots,opposite,same,B),how=plan
    g=w.declare(T);fg=w.declare(F);forest=w.prove(F)
    f=len(labels);a=len(opposite);t=len(same);n=len(T[0]);extra=M-(2*n-3)
    mark='{'+', '.join(map(str,roots))+'}'
    roles={x:f'.inl (.inl (some {j}))' for j,x in enumerate(labels)}
    roles[p]='.inl (.inl none)'
    roles.update({x:f'.inr {j}' for j,x in enumerate(opposite)})
    roles.update({x:f'.inl (.inr {j})' for j,x in enumerate(same)})
    mapping=name+'labels'
    w.put(f'def {mapping} : Fin {n} → (Option (Fin {f}) ⊕ Fin {t}) ⊕ Fin {a} := '+vector(roles[x] for x in T[0]))
    if how:
        H=pruned(F,roots,t);N=2*(f+t)+extra
        if how[0]=='bound':
            hg=w.declare(H);h=w.prove(H);ix=dict(zip(H[0],H[0]));flip=False
        elif how[0]=='nested':
            assertion=emit_second(w,H,N,name+'sub',how[1])
            hg,h=assertion;ix=dict(zip(H[0],H[0]));flip=False
        else:
            result=w.witness(H,N,how[1]);assert result
            _,hg,h,ix,flip=w.mapping(H,result)
        inp='(Sum.elim (Option.elim · '+str(ix[0])+' '+vector(ix[j+1] for j in range(f))+') '+vector(ix[f+1+j] for j in range(t))+')'
        short=name+'short'
        w.put(f'theorem {short} : Universal (PendantPivot.Forward (edge {fg}) {mark} {t}) {N} :=',
              f'  SingleCatalog.placed _ {hg} {inp} {str(flip).lower()} (by decide) (by decide) (by exact @{h}) (by decide)')
        cond=f'(fun _ => by exact @{short})'
    else:cond='(fun impossible => by rw [Fintype.card_fin] at impossible; omega)'
    w.put(f'theorem {name} : Universal (edge {g}) {M} := by',
          f'  intro V _ R ht room',
          f'  apply SingleCatalog.finite_family {g} {fg} {mark} {mapping} {str(not b).lower()} (by decide) (by decide) _ R ht room',
          f'  intro U _ S hs size',
          f'  exact PendantPivot.at_counts (a:={a}) (t:={t}) (extra:={extra}) (edge {fg}) {mark} (by exact @{forest})',
          f'    (by decide) (by decide) {cond} (fun _ => by decide) S hs (by rw [Fintype.card_fin]; exact size)')
    return g,name

import Sumner_TripleReserve87

namespace SumnerLocal.ThreeArmBounds.Pivot.Round87
open Finset MixedBrooms SinkExtension Attachment.Graft Round86 Round85.LastLeaf
open scoped Classical
variable {X V : Type} [Fintype X] [Fintype V]

/-- Two internal reservations also have exactly one common predecessor in P. -/
theorem unique_predecessor {T : V → V → Prop} (tour : Tournament T) {P : Finset V}
    (seven : P.card=7) (cover : CoversPairs T P) {a c : V} (ha : a∈P) (hc : c∈P) (ne : a≠c) :
    ∃! w, w∈P ∧ T w a ∧ T w c := by
  classical
  suffices prop : ∀ i∈P, ∀ j∈P, T i j → ∃! w, w∈P ∧ T w i ∧ T w j by
    by_cases arc : T a c
    · exact prop a ha c hc arc
    · obtain ⟨w,⟨hw,wc,wa⟩,unique⟩ := prop c hc a ha ((tour _ _).mpr ⟨ne.symm,arc⟩)
      exact ⟨w,⟨hw,wa,wc⟩,fun x h => unique x ⟨h.1,h.2.2,h.2.1⟩⟩
  intro i hi j hj ij
  let U := successors T P i ∪ successors T P j
  obtain ⟨v,hv,unique⟩ := unique_common tour seven cover hi hj ((tour _ _).mp ij).1
  have eq : successors T P i∩successors T P j={v} := by
    ext x; rw [mem_inter,mem_succ,mem_succ,mem_singleton]
    constructor
    · rintro ⟨⟨hm,ix⟩,_,jx⟩; exact unique x ⟨hm,ix,jx⟩
    · rintro rfl; exact ⟨⟨hv.1,hv.2.1⟩,hv.1,hv.2.2⟩
  have add := card_union_add_card_inter (successors T P i) (successors T P j)
  rw [eq,card_singleton,(seven_scores tour seven cover hi).1,(seven_scores tour seven cover hj).1] at add
  have sub : U⊆P := union_subset (fun _ h => (mem_succ.mp h).1) (fun _ h => (mem_succ.mp h).1)
  have uc : U.card=5 := by change (successors T P i ∪ successors T P j).card=5; omega
  have outside : (P\U).card=2 := by rw [card_sdiff sub,seven,uc]
  have ih : i∈P\U := mem_sdiff.mpr ⟨hi,fun h => (mem_union.mp h).elim
    (fun a => ((tour _ _).mp (mem_succ.mp a).2).1 rfl) (fun a => ((tour _ _).mp ij).2 (mem_succ.mp a).2)⟩
  let Z := (P\U).erase i
  have zc : Z.card=1 := by rw [show Z=(P\U).erase i from rfl,card_erase_of_mem ih,outside]
  have test (x : V) : x∈Z ↔ x∈P ∧ T x i ∧ T x j := by
    constructor
    · intro h
      obtain ⟨xi,mem⟩ := mem_erase.mp h
      obtain ⟨xp,nm⟩ := mem_sdiff.mp mem
      have ni : ¬T i x := fun a => nm (mem_union_left _ (mem_succ.mpr ⟨xp,a⟩))
      have nj : ¬T j x := fun a => nm (mem_union_right _ (mem_succ.mpr ⟨xp,a⟩))
      exact ⟨xp,(tour _ _).mpr ⟨xi,ni⟩,(tour _ _).mpr ⟨fun e => ni (e.symm ▸ ij),nj⟩⟩
    · rintro ⟨hp,ai,aj⟩
      exact mem_erase.mpr ⟨((tour _ _).mp ai).1,mem_sdiff.mpr ⟨hp,fun h => (mem_union.mp h).elim
        (fun hi => ((tour _ _).mp ai).2 (mem_succ.mp hi).2)
        (fun hj => ((tour _ _).mp aj).2 (mem_succ.mp hj).2)⟩⟩
  obtain ⟨w,hw⟩ := card_pos.mp (show 0<Z.card by omega)
  exact ⟨w,(test w).mp hw,fun x h => card_le_one.mp zc.le x ((test x).mpr h) w hw⟩

/-- If a useful pendant has the same sign as the last leaf and its other parent
is inside P, one of the two reserved vertices is automatically a legal destination. -/
theorem same_sign_gain {D : X → X → Prop} {R : V → V → Prop} {p q l : X} {b : Bool}
    {P : Finset V} (tour : Tournament R) (seven : P.card=7) (cover : CoversPairs (orient R b) P)
    {v a c : V} (hv : v∈P) (ha : a∈predecessors (orient R b) P v)
    (hc : c∈predecessors (orient R b) P v) (ac : a≠c) {f : X ↪ V} (h : Rooted D R p v f)
    (fa : a∈LeafHall.free f) (fc : c∈LeafHall.free f) (qp : q≠p) (lp : l≠p)
    (other : f q∈P) (leaf : Pendant D q l b) (useful : orient R b v (f l)) :
    ∃ (x : V) (e : X ⊕ Fin 1 ↪ V), (x=a ∨ x=c) ∧
      (∀ i j, LeafTransfer.Add D p b 1 i j → R (e i) (e j)) ∧
      e (.inr 0)=f l ∧ e (.inl l)=x ∧ ∀ i, i≠l → e (.inl i)=f i := by
  classical
  have law := orient_law tour b
  have valid : orient R b (f q) a ∨ orient R b (f q) c := by
    by_contra! deny
    have uniq := unique_common law seven cover (mem_pred.mp ha).1 (mem_pred.mp hc).1 ac
    have e : f q=v := uniq.unique ⟨other,(law _ _).mpr ⟨((LeafHall.mem_free f a).mp fa q).symm,deny.1⟩,
        (law _ _).mpr ⟨((LeafHall.mem_free f c).mp fc q).symm,deny.2⟩⟩
      ⟨hv,(mem_pred.mp ha).2,(mem_pred.mp hc).2⟩
    exact qp (f.injective (e.trans h.1.symm))
  have atSite {x : V} (fresh : x∈LeafHall.free f) (move : orient R b (f q) x) :=
    finish_by_relocation h leaf lp fresh move (h.1.symm ▸ useful)
  rcases valid with ar|ar
  · obtain ⟨e,ok⟩ := atSite fa ar; exact ⟨a,e,Or.inl rfl,ok⟩
  · obtain ⟨e,ok⟩ := atSite fc ar; exact ⟨c,e,Or.inr rfl,ok⟩

/-- For a pendant of the opposite sign, only the common internal predecessor
of the reservations can obstruct this two-destination test. -/
theorem opposite_sign_gain {D : X → X → Prop} {R : V → V → Prop} {p q l : X} {b : Bool}
    {P : Finset V} (tour : Tournament R) (seven : P.card=7) (cover : CoversPairs (orient R b) P)
    {v a c z : V} (ha : a∈P) (hc : c∈P) (ac : a≠c)
    (hz : z∈P ∧ orient R b z a ∧ orient R b z c) {f : X ↪ V} (h : Rooted D R p v f)
    (fa : a∈LeafHall.free f) (fc : c∈LeafHall.free f) (other : f q∈P) (neq : f q≠z)
    (lp : l≠p) (leaf : Pendant D q l (!b)) (useful : orient R b v (f l)) :
    Embeds (LeafTransfer.Add D p b 1) R := by
  classical
  have law := orient_law tour b
  have move : orient R b a (f q) ∨ orient R b c (f q) := by
    by_contra! deny
    have uniq := unique_predecessor law seven cover ha hc ac
    exact neq (uniq.unique ⟨other,(law _ _).mpr ⟨(LeafHall.mem_free f a).mp fa q,deny.1⟩,
      (law _ _).mpr ⟨(LeafHall.mem_free f c).mp fc q,deny.2⟩⟩ hz)
  have atSite {x : V} (fresh : x∈LeafHall.free f) (arc : orient R b x (f q)) :
      Embeds (LeafTransfer.Add D p b 1) R := by
    have rev : orient R (!b) (f q) x := by cases b <;> exact arc
    obtain ⟨e,ok,_,_,_⟩ := finish_by_relocation h leaf lp fresh rev (h.1.symm ▸ useful)
    exact ⟨e,ok⟩
  exact move.elim (atSite fa) (atSite fc)

end SumnerLocal.ThreeArmBounds.Pivot.Round87

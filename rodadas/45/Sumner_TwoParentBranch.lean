import Sumner_TwoLeafPools

namespace SumnerLocal.ThreeArmBounds.TwoParents
open Finset MixedBrooms SinkExtension Attachment.Graft
open MixedBrooms.Attachment.Turn.Labels
open MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed
open scoped Classical

def branch {X : Type} (D : X → X → Prop) : Bool ⊕ X → Bool ⊕ X → Prop
  | .inl i, .inl j => i=false ∧ j=true
  | .inl i, .inr _ => i=false
  | .inr _, .inl _ => False
  | .inr i, .inr j => D i j

instance {X : Type} (D : X → X → Prop) [DecidableRel D] : DecidableRel (branch D) := by
  rintro (u|u) (v|v) <;> unfold branch <;> infer_instance

/-- Place the body in the successors of x first. None of it consumes a
predecessor of x. Only its actual size can consume successors of y. -/
theorem two_at_arc {X V : Type} [Fintype X] [Fintype V] (D : X → X → Prop) (m r s : ℕ)
    (body : Universal D m) (R : V → V → Prop) (ht : Tournament R) (x y : V) (xy : R x y)
    (fit : m≤((nb R x).erase y).card) (into : r+s≤(nb (rev R) x).card)
    (away : s+Fintype.card X≤(nb R y).card) :
    Embeds (@Arc (Bool ⊕ X) r s (branch D) (.inl false) (.inl true) false true) R := by
  classical
  let pool := (nb R x).erase y
  obtain ⟨g,good⟩ := body (fun i j : (↑pool : Type) => R i.val j.val) (tournament_pull ht Subtype.val_injective)
    (by rwa [Fintype.card_coe])
  let f := g.trans (Function.Embedding.subtype _)
  let occupied := univ.map f
  have size : occupied.card=Fintype.card X := by simp [occupied]
  have place (i) : f i≠y ∧ R x (f i) :=
    ⟨(mem_erase.mp (g i).property).1,(mem_nb _ _ _).mp (mem_erase.mp (g i).property).2⟩
  have ne := ((ht _ _).mp xy).1
  let piv : Bool ↪ V := ⟨fun t => if t then y else x,by rintro (_|_) (_|_) eq <;> simp_all⟩
  let core := combine piv f (by
    rintro (_|_) i
    · exact ((ht _ _).mp (place i).2).1
    · exact (place i).1.symm)
  have rules (i j) (ij : branch D i j) : R (core i) (core j) := by
    rcases i with (a|a) <;> rcases j with (b|b)
    · obtain ⟨rfl,rfl⟩ := ij; exact xy
    · obtain rfl := ij; exact (place b).2
    · exact ij.elim
    · exact good _ _ ij
  let A := freePool R core (.inl false) false
  let B := freePool R core (.inl true) true
  have aok : nb (rev R) x⊆A := by
    intro t h; have tx := (mem_nb (rev R) x t).mp h
    apply mem_sdiff.mpr; refine ⟨h,?_⟩
    intro used; obtain ⟨c,_,eq⟩ := mem_map.mp used
    rcases c with ((_|_)|i)
    · exact ((ht _ _).mp tx).1 eq.symm
    · change y=t at eq; rw [←eq] at tx; exact ((ht _ _).mp xy).2 tx
    · exact ((ht _ _).mp (place i).2).2 (eq.symm ▸ tx)
  have bok : nb R y\occupied⊆B := by
    intro t h; obtain ⟨h,off⟩ := mem_sdiff.mp h
    have yt := (mem_nb _ _ _).mp h
    apply mem_sdiff.mpr; refine ⟨h,?_⟩
    intro used; obtain ⟨c,_,eq⟩ := mem_map.mp used
    rcases c with ((_|_)|i)
    · change x=t at eq; rw [←eq] at yt; exact ((ht _ _).mp xy).2 yt
    · exact ((ht _ _).mp yt).1 eq
    · exact off (mem_map.mpr ⟨i,mem_univ _,eq⟩)
  have enoughA := into.trans (card_le_card aok)
  have enoughB := (le_card_sdiff occupied (nb R y)).trans (card_le_card bok)
  have enoughU := enoughA.trans (card_le_card (show A⊆A∪B from subset_union_left _ _))
  obtain ⟨h,_,ok⟩ := extend R core rules (.inl false) (.inl true) false true r s
    (show r≤A.card by omega) (show s≤B.card by omega) enoughU
  exact ⟨h,ok⟩

/-- Two distinct vertices in a degree window either realize a one-pivot rule
or form a usable arc for the two-parent construction, in either order. -/
theorem by_degree_window {X Y : Type} [Fintype X] (D : X → X → Prop) (E : Y → Y → Prop)
    (m r s M a l : ℕ) (body : Universal D m) (gate : Pivot.Rule E)
    (role : Y ↪ Nodes (Bool ⊕ X) r s)
    (labels : ∀ i j, E i j → Arc (branch D) (.inl false) (.inl true) false true (role i) (role j))
    (win : (2*a-1)+(2*l-1)+1<M) (inside : gate.incoming≤a)
    (fits : m+1≤l) (right : s+Fintype.card X≤l) (enough : gate.outgoing+r+s≤M) : Universal E M := by
  apply Pivot.of_exact
  intro R ht
  classical
  have choose (S : Finset (Fin M)) (sz : (2*a-1)+(2*l-1)<S.card) :
      ∃ t∈S,a≤(nb (rev R) t).card ∧ l≤(nb R t).card := by
    obtain ⟨t,ts,hi,ho⟩ := Attachment.degrees_on R ht S a l sz
    refine ⟨t,ts,hi.trans (card_le_card ?_),ho.trans (card_le_card ?_)⟩
    · intro v h; exact (mem_nb _ _ _).mpr (mem_filter.mp h).2
    · intro v h; exact (mem_nb _ _ _).mpr (mem_filter.mp h).2
  obtain ⟨u,_,iu,ou⟩ := choose univ (by rw [card_univ,Fintype.card_fin]; omega)
  by_cases high : gate.outgoing≤(nb R u).card
  · exact gate.realize R ht u (inside.trans iu) high
  obtain ⟨v,hv,iv,ov⟩ := choose (univ.erase u) (by rw [card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin]; omega)
  by_cases high' : gate.outgoing≤(nb R v).card
  · exact gate.realize R ht v (inside.trans iv) high'
  have moderate (x y) (xy : R x y) (dx : l≤(nb R x).card) (dy : l≤(nb R y).card)
      (small : ¬gate.outgoing≤(nb R x).card) : Embeds E R := by
    have erased := @pred_card_le_card_erase (Fin M) (nb R x) y (fun u v => Classical.propDecidable (u=v))
    have balance := RootDegrees.degree_total R ht x
    rw [Fintype.card_fin] at balance
    obtain ⟨g,h⟩ := two_at_arc D m r s (by exact @body) R ht x y xy
      ((show m≤(nb R x).card-1 by omega).trans erased) (by omega) (right.trans dy)
    exact ⟨role.trans g,fun i j ij => h _ _ (labels i j ij)⟩
  by_cases uv : R u v
  · exact moderate u v uv ou ov high
  · exact moderate v u ((ht _ _).mpr ⟨(mem_erase.mp hv).1,uv⟩) ov ou high'

end SumnerLocal.ThreeArmBounds.TwoParents

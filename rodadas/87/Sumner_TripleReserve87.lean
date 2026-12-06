import Sumner_SevenRigidity87

namespace SumnerLocal.ThreeArmBounds.Pivot.Round87
open Finset MixedBrooms SinkExtension Attachment.Graft Round86 Round85.LastLeaf
open scoped Classical
variable {X V : Type} [Fintype X] [Fintype V]

/-- Among internal triples, these have no common successor in P when the seven
sites cover pairs. The following theorem proves the stated interpretation. -/
noncomputable def missedTriples (T : V → V → Prop) (P : Finset V) :=
  P.powersetCard 3 \ P.image (predecessors T P)

theorem missed_iff {T : V → V → Prop} (tour : Tournament T) {P A : Finset V}
    (seven : P.card=7) (cover : CoversPairs T P) (ha : A∈P.powersetCard 3) :
    A∈missedTriples T P ↔ ¬∃ v∈P, ∀ x∈A, T x v := by
  classical
  constructor
  · rintro hm ⟨v,hv,rec⟩
    have sub : A⊆predecessors T P v := fun x hx => mem_pred.mpr ⟨(mem_powersetCard.mp ha).1 hx,rec x hx⟩
    have eq := eq_of_subset_of_card_le sub (by rw [(seven_scores tour seven cover hv).2,(mem_powersetCard.mp ha).2])
    exact (mem_sdiff.mp hm).2 (mem_image.mpr ⟨v,hv,eq.symm⟩)
  · intro miss
    apply mem_sdiff.mpr
    refine ⟨ha,?_⟩
    rintro h
    obtain ⟨v,hv,rfl⟩ := mem_image.mp h
    exact miss ⟨v,hv,fun _ hx => (mem_pred.mp hx).2⟩

theorem twenty_eight {T : V → V → Prop} (tour : Tournament T) {P : Finset V}
    (seven : P.card=7) (cover : CoversPairs T P) : (missedTriples T P).card=28 := by
  classical
  have inj : Set.InjOn (predecessors T P) (P : Set V) := by
    intro v hv w hw eq
    by_contra ne
    have contra {i j : V} (hi : i∈P) (same : predecessors T P i=predecessors T P j) (a : T i j) : False := by
      have h : i∈predecessors T P i := same.symm ▸ mem_pred.mpr ⟨hi,a⟩
      exact ((tour _ _).mp (mem_pred.mp h).2).1 rfl
    by_cases a : T v w
    · exact contra hv eq a
    · exact contra hw eq.symm ((tour _ _).mpr ⟨Ne.symm ne,a⟩)
  have sub : P.image (predecessors T P)⊆P.powersetCard 3 := by
    intro A h
    obtain ⟨v,hv,rfl⟩ := mem_image.mp h
    exact mem_powersetCard.mpr ⟨fun _ hx => (mem_pred.mp hx).1,(seven_scores tour seven cover hv).2⟩
  unfold missedTriples
  rw [card_sdiff sub,card_powersetCard,card_image_of_injOn inj,seven]
  decide

/-- Only this particular reservation has to admit a pruned copy. -/
def Avoids (D : X → X → Prop) (R : V → V → Prop) (p : X) (A : Finset V) :=
  ∃ f : X ↪ V, Rooted D R p (f p) f ∧ A⊆LeafHall.free f

theorem avoid_set_of_bound {D : X → X → Prop} {R : V → V → Prop} (tour : Tournament R)
    (p : X) (A : Finset V) {M : ℕ} (old : Universal D M) (room : M+A.card≤Fintype.card V) :
    Avoids D R p A := by
  classical
  let S := Aᶜ
  have sz : M≤Fintype.card S := by rw [Fintype.card_coe,card_compl]; omega
  obtain ⟨g,ok⟩ := old (fun u v : S => R u.val v.val)
    (tournament_pull tour (Subtype.val_injective : Function.Injective (Subtype.val : S → V))) sz
  let f := g.trans (Function.Embedding.subtype _)
  refine ⟨f,⟨rfl,ok⟩,?_⟩
  intro x hx
  apply (LeafHall.mem_free f x).mpr
  intro i eq
  change (g i).val=x at eq
  exact (mem_compl.mp (g i).property) (eq.symm ▸ hx)

theorem root_in_eligible {D : X → X → Prop} {R : V → V → Prop} {p : X} {b : Bool}
    (tour : Tournament R) (no : ¬Embeds (LeafTransfer.Add D p b 1) R)
    {f : X ↪ V} (root : Rooted D R p (f p) f) :
    f p∈eligible D R p b (Fintype.card V-Fintype.card X+(opposite D b p).card) :=
  mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,⟨f,root⟩⟩,degree_of_failure tour root no⟩

/-- One missed triple that can be avoided closes the seven-site case. -/
theorem finish_one_triple {D : X → X → Prop} {R : V → V → Prop} {p : X} {b : Bool}
    (tour : Tournament R) (pairs : AvoidsPairs D R p)
    (P : Finset V) (defP : P=eligible D R p b (Fintype.card V-Fintype.card X+(opposite D b p).card))
    (seven : P.card=7) {A : Finset V} (miss : A∈missedTriples (orient R b) P)
    (available : Avoids D R p A) : Embeds (LeafTransfer.Add D p b 1) R := by
  by_contra no
  subst P
  have cov := pair_coverage tour pairs no
  have bad := (missed_iff (orient_law tour b) seven cov (mem_sdiff.mp miss).1).mp miss
  obtain ⟨f,root,free⟩ := available
  exact bad ⟨f p,root_in_eligible tour no root,fun x hx =>
    (mem_filter.mp (free_subset_opposite tour no root (free hx))).2⟩

/-- Covers triples and all smaller sets. Duplicated coordinates are allowed. -/
def CoversThree (T : V → V → Prop) (P : Finset V) :=
  ∀ a b c : V, ∃ v∈P, T a v ∧ T b v ∧ T c v

/-- Every vertex needs seven successors in P, since its successors cover pairs.
This elementary estimate also treats 8 to 14 eligible sites. -/
theorem fifteen_of_three {T : V → V → Prop} (tour : Tournament T) {P : Finset V}
    (many : 1<Fintype.card V) (cover : CoversThree T P) : 15≤P.card := by
  classical
  obtain ⟨x,_,_⟩ := Fintype.one_lt_card_iff.mp many
  obtain ⟨w,hw,_,_,_⟩ := cover x x x
  apply score_floor tour (show P.Nonempty from ⟨w,hw⟩) 7
  intro i _
  apply seven_of_coverage tour many
  intro a c _
  obtain ⟨v,hv,iv,av,cv⟩ := cover i a c
  exact ⟨v,mem_succ.mpr ⟨hv,iv⟩,av,cv⟩

theorem finish_fourteen {D : X → X → Prop} {R : V → V → Prop} {p : X} {b : Bool}
    (tour : Tournament R) (many : 1<Fintype.card V)
    (available : ∀ A : Finset V, A.card≤3 → Avoids D R p A)
    (few : (eligible D R p b (Fintype.card V-Fintype.card X+(opposite D b p).card)).card≤14) :
    Embeds (LeafTransfer.Add D p b 1) R := by
  classical
  by_contra no
  have cov : CoversThree (orient R b) (eligible D R p b
      (Fintype.card V-Fintype.card X+(opposite D b p).card)) := by
    intro a c d
    let A : Finset V := {a,c,d}
    have card : A.card≤3 := by
      have h := card_insert_le a ({c,d} : Finset V)
      have k := card_insert_le c ({d} : Finset V)
      simp only [card_singleton] at k
      change ({a,c,d} : Finset V).card≤3; omega
    obtain ⟨f,root,free⟩ := available A card
    have wrong (x : V) (h : x∈A) := (mem_filter.mp (free_subset_opposite tour no root (free h))).2
    exact ⟨f p,root_in_eligible tour no root,wrong a (by simp [A]),wrong c (by simp [A]),wrong d (by simp [A])⟩
  have bound := fifteen_of_three (orient_law tour b) many cov
  omega

theorem finish_of_pruned_bound {D : X → X → Prop} {R : V → V → Prop} {p : X} {b : Bool}
    (tour : Tournament R) (many : 1<Fintype.card V) {M : ℕ} (old : Universal D M)
    (room : M+3≤Fintype.card V)
    (few : (eligible D R p b (Fintype.card V-Fintype.card X+(opposite D b p).card)).card≤14) :
    Embeds (LeafTransfer.Add D p b 1) R :=
  finish_fourteen tour many (fun A h => avoid_set_of_bound tour p A old (by omega)) few

end SumnerLocal.ThreeArmBounds.Pivot.Round87

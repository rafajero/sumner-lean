import Sumner_MixedBranch

namespace SumnerLocal.ThreeArmBounds.Pivot.PendantPivot
open Finset MixedBrooms SinkExtension LeafTransfer
open MixedBrooms.Attachment.Turn.Labels
open MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed

/-- The pivot has an outgoing arc to every marked branch root. -/
def Trunk {W : Type} (F : W → W → Prop) (roots : Finset W) : Option W → Option W → Prop
  | none, some w => w ∈ roots
  | some u, some v => F u v
  | _, _ => False

abbrev Forward {W : Type} (F : W → W → Prop) (roots : Finset W) (t : ℕ) :=
  LeafTransfer.Add (Trunk F roots) none true t

abbrev Family {W : Type} (F : W → W → Prop) (roots : Finset W) (a t : ℕ) :=
  LeafTransfer.Add (Forward F roots t) (.inl none) false a

instance {W : Type} [DecidableEq W] (F : W → W → Prop) [DecidableRel F] (roots : Finset W) :
    DecidableRel (Trunk F roots) := by
  rintro (_|i) (_|j) <;> unfold Trunk <;> infer_instance

instance decAdd {X : Type} [DecidableEq X] (D : X → X → Prop) [DecidableRel D]
    (p : X) (b : Bool) (t : ℕ) : DecidableRel (LeafTransfer.Add D p b t) := by
  rintro (i|i) (j|j) <;> unfold LeafTransfer.Add <;> infer_instance

private def peel {W : Type} (t : ℕ) : Option W ⊕ Fin t ↪ Option (W ⊕ Fin t) :=
  ⟨fun z => match z with
    | .inl none => none
    | .inl (some w) => some (.inl w)
    | .inr j => some (.inr j),
   by rintro ((_ | u) | i) ((_ | v) | j) h <;> simp_all⟩

private def cut {W : Type} (F : W → W → Prop) (roots : Finset W) (t : ℕ) :
    Cut (Forward F roots t) (.inl none) false (ForestBudget.Split F (LeafTransfer.Empty (Fin t))) :=
  ⟨peel t, rfl, by
    rintro ((_ | u) | i) ((_ | v) | j) h <;>
      simp_all [Forward, LeafTransfer.Add, Trunk, peel, Model, ForestBudget.Split, LeafTransfer.Empty]⟩

/-- At most 2a−1 vertices can have fewer than a predecessors. -/
theorem few_predecessors {V : Type} [Fintype V] [DecidableEq V] (R : V → V → Prop) (ht : Tournament R) (a : ℕ) :
    (univ.filter (fun v => a ≤ (nb (rev R) v).card))ᶜ.card ≤ 2*a-1 := by
  classical
  let G := univ.filter (fun v => a ≤ (nb (rev R) v).card)
  change Gᶜ.card ≤ 2*a-1
  by_contra! h
  obtain ⟨x,hx,_,many⟩ := Attachment.degrees_on (rev R) (tournament_reverse ht) Gᶜ 0 a (by omega)
  change a ≤ (Gᶜ.filter ((rev R) x)).card at many
  have sub : Gᶜ.filter ((rev R) x) ⊆ nb (rev R) x :=
    fun v hv => (mem_nb _ _ _).mpr (mem_filter.mp hv).2
  exact (mem_compl.mp hx) (mem_filter.mpr ⟨mem_univ _,many.trans (card_le_card sub)⟩)

/-- Only old unmarked forest vertices can occupy an incoming slot at the pivot. -/
private theorem restore {W V : Type} [Fintype W] [Fintype V] {F : W → W → Prop}
    {roots : Finset W} {a t : ℕ} (R : V → V → Prop) (ht : Tournament R)
    (g : Option W ⊕ Fin t ↪ V) (arcs : ∀ i j, Forward F roots t i j → R (g i) (g j))
    (enough : a+(Fintype.card W-roots.card) ≤ (nb (rev R) (g (.inl none))).card) :
    Embeds (Family F roots a t) R := by
  classical
  let old : W ↪ V := ⟨fun w => g (.inl (some w)),by
    intro i j h
    exact Option.some.inj (Sum.inl.inj (g.injective h))⟩
  let used := rootsᶜ.map old
  let pool := nb (rev R) (g (.inl none))
  have count : used.card = Fintype.card W-roots.card := by simp [used,card_compl]
  have bound := le_card_sdiff used pool
  obtain ⟨S,sub,cs⟩ := le_card_iff_exists_subset_card.mp (show a≤(pool\used).card by
    change a+(Fintype.card W-roots.card) ≤ pool.card at enough
    omega)
  let l := labels S cs
  have located (j) := mem_sdiff.mp (sub (labels_mem S cs j))
  have into (j) : R (l j) (g (.inl none)) := (mem_nb (rev R) _ _).mp (located j).1
  have apart (i j) : g i ≠ l j := by
    rintro eq
    rcases i with (_|w)|k
    · exact ((ht _ _).mp (into j)).1 eq.symm
    · by_cases hw : w∈roots
      · have out := arcs (.inl none) (.inl (some w)) hw
        exact ((ht _ _).mp (into j)).2 (eq ▸ out)
      · exact (located j).2 (mem_map.mpr ⟨w,mem_compl.mpr hw,eq⟩)
    · have out := arcs (.inl none) (.inr k) ⟨rfl,rfl⟩
      exact ((ht _ _).mp (into j)).2 (eq ▸ out)
  refine ⟨combine g l apart,?_⟩
  rintro (i|i) (j|j) h
  · exact arcs i j h
  · exact False.elim (Bool.noConfusion h.2)
  · obtain ⟨rfl,_⟩ := h
    exact into i
  · exact h.elim

/-- A host of order 2n−3 suffices. For the short range only the tree after
deleting the incoming leaves has to satisfy its own Sumner bound. -/
theorem at_counts {W : Type} [Fintype W] (F : W → W → Prop) (roots : Finset W)
    {B a t extra : ℕ} (forest : Universal F B) (ha : 0<a) (hf : 0<Fintype.card W)
    (short : Fintype.card W+t<B → Universal (Forward F roots t) (2*(Fintype.card W+t)+extra))
    (room : Fintype.card W+t<B → B+1≤Fintype.card W+a+roots.card+2*t+extra) :
    Universal (Family F roots a t) (2*(Fintype.card W+1+a+t)-3+extra) := by
  classical
  let f := Fintype.card W
  let M := 2*(f+1+a+t)-3+extra
  let B' := max B (f+t)
  have pieces : Universal (ForestBudget.Split F (LeafTransfer.Empty (Fin t))) B' := by
    intro V _ R ht big
    apply ForestBudget.pack (D:=F) (E:=LeafTransfer.Empty (Fin t)) (a:=B) (b:=t)
      (by exact @forest) _ R ht big
    simpa only [Fintype.card_fin] using @empty_bound (Fin t) _
  apply of_exact
  intro R ht
  have direct (v : Fin M) (hi : a≤(nb (rev R) v).card) (ho : B'≤(nb R v).card) :
      Embeds (Family F roots a t) R :=
    at_cut (cut F roots t) (by exact @pieces) a R ht v hi ho
  by_cases fits : B≤f+t
  · obtain ⟨v,_,hi,ho⟩ := Attachment.degrees_on R ht univ a (f+t)
      (by rw [card_univ,Fintype.card_fin]; dsimp [M,f]; omega)
    exact direct v hi (by rwa [show B'=f+t from max_eq_right fits])
  · have lt : Fintype.card W+t<B := Nat.lt_of_not_ge fits
    let G : Finset (Fin M) := univ.filter (fun v => a≤(nb (rev R) v).card)
    have few : Gᶜ.card≤2*a-1 := few_predecessors R ht a
    have big : 2*(Fintype.card W+t)+extra≤Fintype.card (↑G : Type) := by
      rw [Fintype.card_coe]
      have size := G.card_le_univ
      rw [card_compl,Fintype.card_fin] at few
      rw [Fintype.card_fin] at size
      dsimp [M,f] at *; omega
    obtain ⟨e,arcs⟩ := short lt _ (tournament_pull ht
      (Subtype.val_injective : Function.Injective (Subtype.val : (↑G : Type) → Fin M))) big
    let g := e.trans (Function.Embedding.subtype _)
    let v := g (.inl none)
    have hi : a≤(nb (rev R) v).card := (mem_filter.mp (e (.inl none)).property).2
    by_cases ho : B'≤(nb R v).card
    · exact direct v hi ho
    · apply restore R ht g (fun i j h => arcs i j h)
      have total := RootDegrees.degree_total R ht v
      rw [Fintype.card_fin] at total
      rw [show B'=B from max_eq_left (Nat.le_of_lt lt)] at ho
      have size := roots.card_le_univ
      have spare := room lt
      change a+(Fintype.card W-roots.card)≤(nb (rev R) v).card
      try dsimp [M,f] at total
      omega

/-- The two independent counts are the extra opposite leaves r and the new
leaves t on the old branch side. All short certificates concern pruned trees. -/
theorem all_counts {W : Type} [Fintype W] (F : W → W → Prop) (roots : Finset W)
    {B a : ℕ} (forest : Universal F B) (ha : 0<a) (hf : 0<Fintype.card W)
    (short : ∀ j, Fintype.card W+j<B → Universal (Forward F roots j) (2*(Fintype.card W+j)))
    (r t extra : ℕ) (room : B+1≤Fintype.card W+a+roots.card+r+2*t+extra) :
    Universal (Family F roots (a+r) t) (2*(Fintype.card W+1+a+r+t)-3+extra) := by
  intro V _ R ht size
  exact at_counts F roots (a:=a+r) (t:=t) (extra:=extra) (by exact @forest) (by omega) hf
    (fun h => by intro V _ R ht size; exact short t h R ht (by omega))
    (fun _ => by omega) R ht (by omega)

/-- A strict inductive reduction when the forest fits in f+a positions:
only pruned trees of order strictly smaller than the starting f+1+a are used. -/
theorem from_smaller {W : Type} [Fintype W] (F : W → W → Prop) (roots : Finset W)
    {B a : ℕ} (forest : Universal F B) (ha : 0<a) (hf : 0<Fintype.card W)
    (marks : 0<roots.card) (budget : B≤Fintype.card W+a)
    (smaller : ∀ j, j<a → Universal (Forward F roots j) (2*(Fintype.card W+j)))
    (r t : ℕ) : Universal (Family F roots (a+r) t) (2*(Fintype.card W+1+a+r+t)-3) :=
  all_counts F roots (by exact @forest) ha hf
    (fun j h => by exact @smaller j (by omega)) r t 0 (by omega)

/-- If the forest fits at the starting order and at least two branches meet
the pivot on the growing side, even the short pruned trees stay within that order. -/
theorem through_base {W : Type} [Fintype W] (F : W → W → Prop) (roots : Finset W)
    {B a : ℕ} (forest : Universal F B) (ha : 0<a) (hf : 0<Fintype.card W)
    (marks : 2≤roots.card) (budget : B≤Fintype.card W+a+1)
    (small : ∀ j, j≤a → Universal (Forward F roots j) (2*(Fintype.card W+j)))
    (r t : ℕ) : Universal (Family F roots (a+r) t) (2*(Fintype.card W+1+a+r+t)-3) :=
  all_counts F roots (by exact @forest) ha hf
    (fun j h => by exact @small j (by omega)) r t 0 (by omega)

end SumnerLocal.ThreeArmBounds.Pivot.PendantPivot

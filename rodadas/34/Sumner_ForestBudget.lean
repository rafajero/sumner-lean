import Sumner_SinkExtension

namespace SumnerLocal.ThreeArmBounds.ForestBudget
open Finset MixedBrooms SinkExtension
open MixedBrooms.Attachment.Turn.Labels

/-- A disjoint union, with both pieces retaining all their labels. -/
def Split {U W : Type} (D : U → U → Prop) (E : W → W → Prop) :
    U ⊕ W → U ⊕ W → Prop
  | .inl u, .inl v => D u v
  | .inr u, .inr v => E u v
  | _, _ => False

/-- Embed D first. Only its actual vertices are spent, regardless of its bound. -/
theorem pack {U W : Type} [Fintype U] {D : U → U → Prop} {E : W → W → Prop}
    {a b : ℕ} (left : Universal D a) (right : Universal E b) :
    Universal (Split D E) (max a (Fintype.card U+b)) := by
  intro V _ R ht room
  classical
  obtain ⟨f,fa⟩ := left R ht ((le_max_left _ _).trans room)
  let used := univ.map f
  let free : Finset V := univ \ used
  have count : used.card=Fintype.card U := by simp [used]
  have spare : b ≤ Fintype.card (↑free : Type) := by
    have h := (le_max_right _ _).trans room
    rw [Fintype.card_coe,show free=univ \ used from rfl,card_sdiff (subset_univ _),card_univ,count]
    omega
  obtain ⟨g,ga⟩ := right _ (tournament_pull ht
    (Subtype.val_injective : Function.Injective (Subtype.val : (↑free : Type) → V))) spare
  let G : W ↪ V := g.trans (Function.Embedding.subtype _)
  let both := combine f G (by
    intro u v eq
    have mem : f u ∈ used := mem_map.mpr ⟨u,mem_univ _,rfl⟩
    change f u = (g v).val at eq
    exact (mem_sdiff.mp (g v).property).2 (eq ▸ mem))
  refine ⟨both,?_⟩
  rintro (x|x) (y|y) arc
  · exact fa x y arc
  · exact arc.elim
  · exact arc.elim
  · exact ga x y arc

/-- Any injective interpretation preserving the arcs transports a certificate. -/
theorem transport {U W : Type} {D : U → U → Prop} {E : W → W → Prop}
    (i : U ↪ W) (arcs : ∀ u v, D u v → E (i u) (i v)) {a : ℕ}
    (bound : Universal E a) : Universal D a := by
  intro V _ R ht room
  obtain ⟨f,fa⟩ := bound R ht room
  exact ⟨i.trans f,fun u v h => fa _ _ (arcs u v h)⟩

/-- Attach incoming arcs to any chosen vertices of the forest and adjoin a sink.
For a tree choose one attachment per component. A certificate for the whole
forest in its own order gives Sumner's bound for the enlarged tree. -/
theorem common_sink {U : Type} [Fintype U] {D : U → U → Prop} (mark : U → Prop)
    {p : ℕ} (positive : 0<p) (size : Fintype.card U≤p) (forest : Universal D p) :
    Universal (SinkExtension.Arc D mark 0) (2*p) := by
  intro V _ R ht room
  obtain ⟨y,_,_,dy⟩ := Attachment.degrees_on (fun u v => R v u) (tournament_reverse ht)
    univ 0 p (by rw [card_univ]; omega)
  apply SinkExtension.at_sink D mark 0 R ht y
  · apply forest _ (tournament_pull ht Subtype.val_injective)
    rw [Fintype.card_coe]
    exact dy
  · exact (by simpa using size.trans dy)

/-- Spending the other components' positions absorbs the excess of the first.
The last piece must fit in its own order. Both pieces can themselves be unions. -/
theorem zero_reserve {U W : Type} [Fintype U] [Fintype W] {D : U → U → Prop}
    {E : W → W → Prop} {a : ℕ} (first : Universal D a)
    (fits : a ≤ Fintype.card U+Fintype.card W) (last : Universal E (Fintype.card W)) :
    Universal (Split D E) (Fintype.card (U ⊕ W)) := by
  intro V _ R ht room
  apply pack (D := D) (E := E) (a := a) (b := Fintype.card W) (by exact @first) (by exact @last) R ht
  rwa [max_eq_right fits,← Fintype.card_sum]

end SumnerLocal.ThreeArmBounds.ForestBudget

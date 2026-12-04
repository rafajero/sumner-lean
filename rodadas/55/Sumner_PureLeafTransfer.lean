import Sumner_TwoLeafPools
import Sumner_Pivot

namespace SumnerLocal.ThreeArmBounds.LeafTransfer
open Finset MixedBrooms SinkExtension Attachment.Graft
open MixedBrooms.Attachment.Turn.Labels
open MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed
open scoped Classical

/-- The original labels and an arbitrary number of private leaves at one parent. -/
def Add {X : Type} (D : X → X → Prop) (p : X) (b : Bool) (t : ℕ) :
    X ⊕ Fin t → X ⊕ Fin t → Prop
  | .inl i,.inl j => D i j
  | .inl i,.inr _ => i=p ∧ b=true
  | .inr _,.inl j => j=p ∧ b=false
  | .inr _,.inr _ => False

def Empty (X : Type) : X → X → Prop := fun _ _ => False

theorem empty_bound (X : Type) [Fintype X] : Universal (Empty X) (Fintype.card X) := by
  intro V _ R _ room
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le room
  exact ⟨f,fun _ _ h => h.elim⟩

/-- Deleting the root leaves a subgraph of F. Every allowed old edge at the
root has direction opposite to the new leaves. -/
def Model {U : Type} (F : U → U → Prop) (b : Bool) : Option U → Option U → Prop
  | none,none => False
  | none,some _ => b=false
  | some _,none => b=true
  | some i,some j => F i j

structure Cut {X U : Type} (D : X → X → Prop) (p : X) (b : Bool) (F : U → U → Prop) where
  label : X ↪ Option U
  root : label p=none
  arrows : ∀ i j,D i j → Model F b (label i) (label j)

private noncomputable def inCode {U L : Type} : Option U ⊕ L ↪ L ⊕ (U ⊕ Unit) :=
  ⟨fun x => match x with
    | .inl none => .inr (.inr ())
    | .inl (some i) => .inr (.inl i)
    | .inr j => .inl j,
   by rintro ((_ | a) | a) ((_ | b) | b) h <;> simp_all⟩

private noncomputable def outCode {U L : Type} : Option U ⊕ L ↪ U ⊕ (L ⊕ Unit) :=
  ⟨fun x => match x with
    | .inl none => .inr (.inr ())
    | .inl (some i) => .inl i
    | .inr j => .inr (.inl j),
   by rintro ((_ | a) | a) ((_ | b) | b) h <;> simp_all⟩

private theorem inCode_edges {U} (F : U → U → Prop) (t : ℕ) (u v : Option U ⊕ Fin t)
    (h : Add (Model F false) none false t u v) :
    Pivot.Arc (Empty (Fin t)) F (inCode u) (inCode v) := by
  rcases u with (_|i)|i <;> rcases v with (_|j)|j <;>
    simp_all [Add,Model,Pivot.Arc,inCode,Empty]

private theorem outCode_edges {U} (F : U → U → Prop) (t : ℕ) (u v : Option U ⊕ Fin t)
    (h : Add (Model F true) none true t u v) :
    Pivot.Arc F (Empty (Fin t)) (outCode u) (outCode v) := by
  rcases u with (_|i)|i <;> rcases v with (_|j)|j <;>
    simp_all [Add,Model,Pivot.Arc,outCode,Empty]

theorem map_arrows {X U : Type} {D : X → X → Prop} {F : U → U → Prop} {p q}
    (f : X ↪ U) (fp : f p=q) (arcs : ∀ i j,D i j → F (f i) (f j))
    (b : Bool) (t : ℕ) (u v : X ⊕ Fin t) (h : Add D p b t u v) :
    Add F q b t (Sum.map f id u) (Sum.map f id v) := by
  rcases u with i|i <;> rcases v with j|j
  · exact arcs i j h
  · exact ⟨(congrArg f h.1).trans fp,h.2⟩
  · exact ⟨(congrArg f h.1).trans fp,h.2⟩
  · exact h.elim

theorem at_cut {X U V : Type} [Fintype V] {D : X → X → Prop} {p b} {F : U → U → Prop}
    (c : Cut D p b F) {B : ℕ} (forest : Universal F B) (t : ℕ)
    (R : V → V → Prop) (ht : Tournament R) (x : V)
    (leaves : t≤(nb (orient R b) x).card) (opposite : B≤(nb (orient R (!b)) x).card) :
    Embeds (Add D p b t) R := by
  have kept (u v) (h : Add D p b t u v) := map_arrows c.label c.root c.arrows b t u v h
  have empty : Universal (Empty (Fin t)) t := by simpa only [Fintype.card_fin] using @empty_bound (Fin t) _
  cases b
  · obtain ⟨f,arcs⟩ := Pivot.at_vertex (D:=Empty (Fin t)) (E:=F)
      (by exact @empty) (by exact @forest) R ht x leaves opposite
    exact ⟨((Function.Embedding.sumMap c.label (Function.Embedding.refl (Fin t))).trans inCode).trans f,fun u v h => arcs _ _ (inCode_edges F t _ _ (kept u v h))⟩
  · obtain ⟨f,arcs⟩ := Pivot.at_vertex (D:=F) (E:=Empty (Fin t))
      (by exact @forest) (by exact @empty) R ht x opposite leaves
    exact ⟨((Function.Embedding.sumMap c.label (Function.Embedding.refl (Fin t))).trans outCode).trans f,fun u v h => arcs _ _ (outCode_edges F t _ _ (kept u v h))⟩

/-- The root and any known opposite neighbors cannot consume a leaf slot. -/
private theorem extend_free {X V : Type} [Fintype X] [Fintype V] {D : X → X → Prop}
    (R : V → V → Prop) (ht : Tournament R) (f : X ↪ V) (arcs : ∀ i j,D i j → R (f i) (f j))
    (p : X) (b : Bool) (t : ℕ) (blocked : Finset X)
    (safe : ∀ i∈blocked,i=p ∨ orient D (!b) p i)
    (enough : t+(Fintype.card X-blocked.card)≤(nb (orient R b) (f p)).card) :
    Embeds (Add D p b t) R := by
  classical
  let A := nb (orient R b) (f p)
  let used := blockedᶜ.map f
  have size : used.card=Fintype.card X-blocked.card := by simp [used,card_compl]
  have count := le_card_sdiff used A
  obtain ⟨slots,sub,card⟩ := le_card_iff_exists_subset_card.mp (show t≤(A\used).card by
    change t+(Fintype.card X-blocked.card)≤A.card at enough; omega)
  let g := labels slots card
  have located (j) := mem_sdiff.mp (sub (labels_mem slots card j))
  have incident (j) : orient R b (f p) (g j) := (mem_nb _ _ _).mp (located j).1
  have apart (i j) : f i≠g j := by
    rintro eq
    by_cases hi : i∈blocked
    · rcases safe i hi with rfl|h
      · exact ((orient_law ht b _ _).mp (incident j)).1 eq
      · have a := incident j
        rw [← eq] at a
        cases b
        · exact ((ht _ _).mp a).2 (arcs _ _ h)
        · exact ((ht _ _).mp a).2 (arcs _ _ h)
    · exact (located j).2 (mem_map.mpr ⟨i,mem_compl.mpr hi,eq⟩)
  refine ⟨combine f g apart,?_⟩
  rintro (i|i) (j|j) h
  · exact arcs _ _ h
  · obtain ⟨rfl,rfl⟩ := h; exact incident j
  · obtain ⟨rfl,rfl⟩ := h; exact incident i
  · exact h.elim

/-- A small opposite neighborhood leaves enough unused neighbors for the new
leaves. A large one accommodates the forest after deleting the root. -/
theorem transfer {X U : Type} [Fintype X] {D : X → X → Prop} {p b} {F : U → U → Prop}
    (c : Cut D p b F) {K B : ℕ} (old : Universal D K) (forest : Universal F B)
    (blocked : Finset X) (safe : ∀ i∈blocked,i=p ∨ orient D (!b) p i)
    (t M : ℕ) (coreRoom : K+2*t≤M)
    (leafRoom : B+t+(Fintype.card X-blocked.card)≤M) : Universal (Add D p b t) M := by
  classical
  apply Pivot.of_exact
  intro R ht
  let good := (univ : Finset (Fin M)).filter (fun v => t≤(nb (orient R b) v).card)
  have few : goodᶜ.card≤2*t := by
    by_contra! h
    obtain ⟨x,hx,_,many⟩ := Attachment.degrees_on (orient R b) (orient_law ht b) goodᶜ 0 t (by omega)
    change t≤(goodᶜ.filter ((orient R b) x)).card at many
    have upper : goodᶜ.filter ((orient R b) x) ⊆ nb (orient R b) x :=
      fun v hv => (mem_nb _ _ _).mpr (mem_filter.mp hv).2
    exact (mem_compl.mp hx) (mem_filter.mpr ⟨mem_univ _,many.trans (card_le_card upper)⟩)
  have room : K≤Fintype.card (↑good : Type) := by
    rw [Fintype.card_coe]; rw [card_compl,Fintype.card_fin] at few
    have := good.card_le_univ; rw [Fintype.card_fin] at this; omega
  obtain ⟨f,arcs⟩ := old _ (tournament_pull ht
    (Subtype.val_injective : Function.Injective (Subtype.val : (↑good : Type) → Fin M))) room
  let g := f.trans (Function.Embedding.subtype _)
  have qualifies : t≤(nb (orient R b) (g p)).card := (mem_filter.mp (f p).property).2
  by_cases fits : B≤(nb (orient R (!b)) (g p)).card
  · exact at_cut c (by exact @forest) t R ht (g p) qualifies fits
  · apply extend_free R ht g (fun i j h => arcs i j h) p b t blocked safe
    have total := RootDegrees.degree_total R ht (g p)
    rw [Fintype.card_fin] at total
    cases b
    · change ¬ B≤(nb R (g p)).card at fits
      change _≤(nb (rev R) (g p)).card; omega
    · change ¬ B≤(nb (rev R) (g p)).card at fits
      change _≤(nb R (g p)).card; omega

/-- Once the numerical inequality holds for a leaves, the Sumner bound holds
also for every larger number a+k of identical leaves, using the same cut. -/
theorem sumner_tail {X U : Type} [Fintype X] {D : X → X → Prop} {p b} {F : U → U → Prop}
    (c : Cut D p b F) {B : ℕ} (order : 2≤Fintype.card X)
    (old : Universal D (2*Fintype.card X-2)) (forest : Universal F B)
    (blocked : Finset X) (safe : ∀ i∈blocked,i=p ∨ orient D (!b) p i)
    (a k : ℕ) (start : B+2≤Fintype.card X+blocked.card+a) :
    Universal (Add D p b (a+k)) (2*(Fintype.card X+a+k)-2) := by
  intro V _ R ht room
  have size := blocked.card_le_univ
  apply transfer c (by exact @old) (by exact @forest) blocked safe _ _ (by omega) _ R ht room
  omega

end SumnerLocal.ThreeArmBounds.LeafTransfer

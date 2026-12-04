import Sumner_PureLeafTransfer
import Sumner_PortBatch

namespace SumnerLocal.ThreeArmBounds.Pivot.LeafCertificates
open Finset MixedBrooms SinkExtension LeafTransfer Attachment.Graft
open MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed

def reflect {X : Type} (b : Bool) (D : X → X → Prop) := if b then rev D else D

instance {X : Type} (b : Bool) (D : X → X → Prop) [DecidableRel D] :
    DecidableRel (reflect b D) := by
  cases b <;> intro i j <;> simp only [reflect,Bool.false_eq_true,ite_false,ite_true,rev] <;> infer_instance

theorem relabel {n m K M : ℕ} (G : Edges n) (H : Edges m) (f : Fin n → Fin m) (b : Bool)
    (inj : Function.Injective f)
    (arcs : G.all (fun a => decide (reflect b (edge H) (f a.1) (f a.2)))=true)
    (old : Universal (edge H) K) (room : K≤M) : Universal (edge G) M := by
  intro V _ R law h
  have maps (i j) (a : edge G i j) := of_decide_eq_true (List.all_eq_true.mp arcs (i,j) a)
  cases b
  · obtain ⟨g,hg⟩ := old R law (by omega)
    exact ⟨(⟨f,inj⟩ : _ ↪ _).trans g,fun i j e => hg _ _ (maps i j e)⟩
  · obtain ⟨g,hg⟩ := old (rev R) (tournament_reverse law) (by omega)
    exact ⟨(⟨f,inj⟩ : _ ↪ _).trans g,fun i j e => hg _ _ (maps i j e)⟩

instance decModel {U : Type} {F : U → U → Prop} [DecidableRel F] (b : Bool) :
    DecidableRel (Model F b) := by
  rintro (_|i) (_|j) <;> unfold Model <;> infer_instance

/-- Preserve the sorted labels on either side of the deleted pivot. -/
def skip {n : ℕ} (p j : Fin (n+1)) : Option (Fin n) :=
  if h : j.val<p.val then some ⟨j.val,by omega⟩
  else if h' : p.val<j.val then some ⟨j.val-1,by omega⟩ else none

theorem skip_injective {n : ℕ} (p : Fin (n+1)) : Function.Injective (skip p) := by
  intro i j eq
  apply Fin.ext
  unfold skip at eq
  split at eq <;> split at eq
  all_goals repeat' split at eq
  all_goals first | contradiction | (have a := congrArg Fin.val (Option.some.inj eq); dsimp at a; omega) | omega

theorem skip_root {n : ℕ} (p : Fin (n+1)) : skip p p=none := by simp [skip]

def cut {n : ℕ} (G : Edges (n+1)) (p : Fin (n+1)) (b : Bool) (F : Edges n)
    (h : G.all (fun e => decide (Model (edge F) b (skip p e.1) (skip p e.2)))=true) :
    Cut (edge G) p b (edge F) :=
  ⟨⟨skip p,skip_injective p⟩, skip_root p,
   fun i j hij => of_decide_eq_true (List.all_eq_true.mp h (i,j) hij)⟩

/-- Uniform threshold without a separate forest bound: the deleted forest
embeds through the old relation when its retained arcs map back into it. -/
theorem uniform {X U : Type} [Fintype X] {D : X → X → Prop} {F : U → U → Prop} {p b}
    (c : Cut D p b F) (into : U ↪ X) (arrows : ∀ i j,F i j → D (into i) (into j))
    (order : 2≤Fintype.card X) (old : Universal D (2*Fintype.card X-2))
    (blocked : Finset X) (safe : ∀ i∈blocked,i=p ∨ orient D (!b) p i)
    (t : ℕ) (enough : Fintype.card X≤blocked.card+t) :
    Universal (Add D p b t) (2*(Fintype.card X+t)-2) := by
  intro V _ R ht room
  have forest : Universal F (2*Fintype.card X-2) := by
    intro W _ H hw h
    obtain ⟨f,hf⟩ := old H hw h
    exact ⟨into.trans f,fun i j a => hf _ _ (arrows i j a)⟩
  apply transfer c (by exact @old) (by exact @forest) blocked safe _ _ (by omega) _ R ht room
  have := blocked.card_le_univ
  omega

def PureTail (G : Edges 16) (p : Fin 16) (b : Bool) (a : ℕ) : Prop :=
  ∀ t,a≤t → Universal (Add (edge G) p b t) (30+2*t)

theorem tail (G : Edges 16) (p : Fin 16) (b : Bool) (F : Edges 15) (B a : ℕ)
    (old : Universal (edge G) 30) (forest : Universal (edge F) B)
    (arcs : G.all (fun e => decide (Model (edge F) b (skip p e.1) (skip p e.2)))=true)
    (keep : Finset (Fin 16)) (safe : ∀ i∈keep,i=p ∨ orient (edge G) (!b) p i)
    (start : B+2≤16+keep.card+a) : PureTail G p b a := by
  intro t ht V _ R law room
  apply transfer (cut G p b F arcs) (by exact @old) (by exact @forest) keep safe t (30+2*t) (by omega) _ R law room
  have card := keep.card_le_univ
  simp only [Fintype.card_fin] at *
  omega

theorem add_zero {X : Type} {D : X → X → Prop} (p : X) (b : Bool) {M}
    (old : Universal D M) : Universal (Add D p b 0) M := by
  intro V _ R law room
  obtain ⟨f,h⟩ := old R law room
  let h0 : X ⊕ Fin 0 ↪ X := ⟨Sum.elim id Fin.elim0,by
    rintro (i|i) (j|j) e
    · exact congrArg Sum.inl e
    all_goals first | exact i.elim0 | exact j.elim0⟩
  refine ⟨h0.trans f,?_⟩
  rintro (i|i) (j|j) e
  · exact h _ _ e
  all_goals first | exact i.elim0 | exact j.elim0

structure Entry where
  id : String
  G : Edges 16
  pivot : Fin 16
  outgoing : Bool
  threshold : ℕ
  certified : PureTail G pivot outgoing threshold

end SumnerLocal.ThreeArmBounds.Pivot.LeafCertificates

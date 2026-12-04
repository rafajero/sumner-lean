import Mathlib.Data.Fintype.Option
import Sumner_DeferredLeaves
import Sumner_PivotPieces

namespace SumnerLocal.ThreeArmBounds.AlternatingSpine
open Finset MixedBrooms SinkExtension

/-- One end of the spine, its neighboring inner pivot, one private leaf of the
inner pivot, and k private leaves of the end. -/
inductive Wing (k : ℕ) where
  | joint | tip | mark | leaf (i : Fin k)
  deriving DecidableEq

namespace Wing
private noncomputable def code (k : ℕ) : Wing k ≃ Option (Option (Option (Fin k))) where
  toFun
    | .joint => none
    | .tip => some none
    | .mark => some (some none)
    | .leaf i => some (some (some i))
  invFun
    | none => .joint
    | some none => .tip
    | some (some none) => .mark
    | some (some (some i)) => .leaf i
  left_inv := by rintro (_|_|_|i) <;> rfl
  right_inv := by rintro (_|_|_|i) <;> rfl

noncomputable instance (k) : Fintype (Wing k) := Fintype.ofEquiv _ (code k).symm

@[simp] theorem card (k) : Fintype.card (Wing k)=k+3 := by
  rw [Fintype.card_congr (code k)]
  simp

def parent {k} : Wing k → Wing k
  | .joint | .tip | .mark => .joint
  | .leaf _ => .tip

def depth {k} : Wing k → ℕ
  | .joint => 0
  | .tip | .mark => 1
  | .leaf _ => 2
end Wing

abbrev Nodes (a b : ℕ) := Wing a ⊕ Wing b
def inward {k} (i j : Wing k) := i≠.joint ∧ i.parent=j
instance {k} : DecidableRel (@inward k) := fun i j => by unfold inward; infer_instance

/-- Left outer leaves → u → v ← w → z → right outer leaves.
The two fixed leaves point into v and away from w, respectively. -/
def Arc {a b} : Nodes a b → Nodes a b → Prop
  | .inl u, .inl v => inward u v
  | .inr u, .inr v => inward v u
  | .inr u, .inl v => u=.joint ∧ v=.joint
  | .inl _, .inr _ => False

instance {a b} : DecidableRel (@Arc a b) := by
  rintro (u|u) (v|v) <;> unfold Arc <;> infer_instance

@[simp] theorem order (a b) : Fintype.card (Nodes a b)=a+b+6 := by
  simp only [Nodes,Fintype.card_sum,Wing.card]; omega

theorem flip {a b} (u v : Nodes a b) : Arc u v ↔ Arc v.swap u.swap := by
  cases u <;> cases v <;> simp [Arc,and_comm]

/-- The stored arborescence embedding gives 2m−1 without counting individual tips. -/
private theorem out_tree {X : Type} [Fintype X] (r : X) (p : X → X) (rank : X → ℕ)
    (pr : p r=r) (less : ∀ i, i≠r → rank (p i)<rank i) :
    Universal (Greedy.Child p r) (2*Fintype.card X-1) := by
  let A := Plan.fromParent r p rank pr less
  intro V _ R ht room
  have size : Fintype.card A.Node=Fintype.card X := rfl
  have few := A.tips.card_le_univ
  obtain ⟨f,h⟩ := A.embed R ht (by omega)
  exact ⟨f,fun u v uv => (h u).1 v ((A.mem u v).mpr uv)⟩

private theorem wing_out (k) : Universal (fun i j : Wing k => inward j i) (2*k+5) := by
  intro V _ R ht room
  apply out_tree (.joint : Wing k) Wing.parent Wing.depth rfl _ R ht
  · rw [Wing.card]; omega
  · rintro (_|_|_|i) ne <;> simp_all [Wing.parent,Wing.depth]

private def starIn (k) (u v : Option (Fin k)) := u≠none ∧ v=none
private theorem star_in (k) : Universal (starIn k) (2*k+1) := by
  intro V _ R ht room
  let r : Option (Fin k) := none
  let p := fun _ : Option (Fin k) => r
  let rank := fun x : Option (Fin k) => if x.isSome then 1 else 0
  have less : ∀ i, i≠r → rank (p i)<rank i := by rintro (_|i) ne <;> simp_all [r,p,rank]
  obtain ⟨f,h⟩ := out_tree r p rank rfl less (fun u v => R v u) (tournament_reverse ht)
    (by simp only [Fintype.card_option,Fintype.card_fin]; omega)
  exact ⟨f,fun _ _ uv => h _ _ ⟨uv.1,uv.2.symm⟩⟩

private theorem isolates (X : Type) [Fintype X] :
    Universal (fun _ _ : X => False) (Fintype.card X) := by
  intro V _ _ _ room
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le room
  exact ⟨f,fun _ _ => False.elim⟩

private abbrev Rest (a b) := Wing b ⊕ (Option (Fin a) ⊕ Unit)
private abbrev restArc (a b) : Rest a b → Rest a b → Prop :=
  ForestBudget.Split (fun i j => inward j i) (ForestBudget.Split (starIn a) (fun _ _ => False))

/-- Once v is fixed as a sink, place the outward wing, the incoming star and
the singleton, spending only the number of vertices actually used at each step. -/
private theorem forest (a b) : Universal (restArc a b) (a+b+5+max a b) := by
  have tail : Universal (ForestBudget.Split (starIn a) (fun _ _ : Unit => False))
      (max (2*a+1) (Fintype.card (Option (Fin a))+Fintype.card Unit)) := by
    intro W _ H hW fits
    exact ForestBudget.pack (D := starIn a) (E := fun _ _ : Unit => False)
      (by exact @star_in a) (by exact @isolates Unit _) H hW fits
  intro V _ R ht room
  apply ForestBudget.pack (D := fun i j : Wing b => inward j i)
    (E := ForestBudget.Split (starIn a) (fun _ _ : Unit => False))
    (by exact @wing_out b) (by exact @tail) R ht
  simp only [Wing.card,Fintype.card_option,Fintype.card_fin,Fintype.card_unit]
  omega

private def role {a b} : Nodes a b → Rest a b ⊕ (Fin 0 ⊕ Unit)
  | .inl .joint => .inr (.inr ())
  | .inl .tip => .inl (.inr (.inl none))
  | .inl .mark => .inl (.inr (.inr ()))
  | .inl (.leaf i) => .inl (.inr (.inl (some i)))
  | .inr x => .inl (.inl x)

private theorem injective {a b} : Function.Injective (@role a b) := by
  rintro ((_|_|_|i)|x) ((_|_|_|j)|y) h <;> simp_all [role]

private theorem preserves {a b} (u v : Nodes a b) (h : Arc u v) :
    Pivot.Arc (restArc a b) (fun _ _ : Fin 0 => False) (role u) (role v) := by
  rcases u with (u|u) <;> rcases v with (v|v)
  · cases u <;> cases v <;> simp_all [Arc,inward,Wing.parent,role,Pivot.Arc,restArc,ForestBudget.Split,starIn]
  · exact False.elim h
  · obtain ⟨rfl,rfl⟩ := h; trivial
  · exact h

def sinkRule (a b) : Pivot.Rule (@Arc a b) :=
  Pivot.from_forests ⟨role,injective⟩ preserves (a+b+5+max a b) 0
    (by exact @forest a b) (by simpa using @isolates (Fin 0) _)

def sourceRule (a b) : Pivot.Rule (@Arc a b) where
  incoming := 0
  outgoing := b+a+5+max b a
  realize R ht x hi ho := by
    obtain ⟨f,edges⟩ := (sinkRule b a).realize (fun u v => R v u) (tournament_reverse ht) x ho hi
    exact ⟨(Equiv.sumComm _ _).toEmbedding.trans f,fun u v uv => edges _ _ ((flip u v).mp uv)⟩

end SumnerLocal.ThreeArmBounds.AlternatingSpine

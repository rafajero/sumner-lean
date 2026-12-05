import Sumner_HallRepair

namespace SumnerLocal.ThreeArmBounds.Pivot.LeafHall.Order17
open Finset MixedBrooms
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000

/-- The j-th bit of row i denotes the arc from i to j. See verify17.py for
an independent construction from a cyclic tournament and a short list of edits. -/
def treeGood : List (Nat) :=
  [7170, 24576, 10, 0, 40, 0, 160, 0,
   640, 98304, 0, 0, 0, 0, 0, 0,
   0]

def hostGood : List (Nat) :=
  [8190, 15352, 524282, 1048544, 2097128, 4194176, 8388512, 16776704,
   33554048, 67107840, 134215682, 268431360, 536862720, 1073725441, 2147450883, 4294901763,
   4294836227, 4294705155, 4294443011, 4293918727, 4292870159, 4290773023, 4286578751, 4278190207,
   4261413119, 4227858943, 4160750591, 4026533887, 3758100479, 3221233663, 2147500031, 32767]

def copyGood : List (Fin 32) :=
  [16, 1, 2, 3, 4, 5, 6, 7,
   8, 9, 0, 17, 18, 11, 12, 14,
   15]

def treeHard : List (Nat) :=
  [7170, 0, 10, 0, 40, 0, 160, 0,
   640, 98304, 0, 0, 0, 2, 2, 0,
   0]

def hostHard : List (Nat) :=
  [8190, 4294960120, 517114, 1048544, 2097128, 4194176, 8388512, 16776704,
   33554048, 67107840, 6150, 4102, 6, 1073732609, 2147458049, 4294908929,
   4294843393, 4294712321, 4294450177, 4293925893, 4292877325, 4290780189, 4286585917, 4278197373,
   4261420285, 4227866109, 4160757757, 4026540029, 3758104573, 3221233661, 2147500029, 32765]

def copyHard : List (Fin 32) :=
  [1, 17, 2, 3, 4, 5, 6, 7,
   8, 9, 18, 19, 20, 13, 16, 14,
   15]

def Arc (good : Bool) (x y : Fin 17) : Prop :=
  ((if good then treeGood else treeHard).get! x.val).testBit y.val = true

def Host (good : Bool) (x y : Fin 32) : Prop :=
  ((if good then hostGood else hostHard).get! x.val).testBit y.val = true

instance (good : Bool) : DecidableRel (Arc good) := fun _ _ => inferInstanceAs (Decidable (_ = true))
instance (good : Bool) : DecidableRel (Host good) := fun _ _ => inferInstanceAs (Decidable (_ = true))

theorem tournaments (good : Bool) : Tournament (Host good) := by
  change ∀ x y, Host good x y ↔ x ≠ y ∧ ¬Host good y x
  cases good <;> decide

def copy (good : Bool) (i : Fin 17) : Fin 32 :=
  (if good then copyGood else copyHard).get! i.val

theorem full_embeddings (good : Bool) :
    Function.Injective (copy good) ∧ ∀ i j, Arc good i j → Host good (copy good i) (copy good j) := by
  change (∀ i j, copy good i = copy good j → i = j) ∧ _
  cases good <;> decide

def openSlot (x : Fin 32) : Prop := x.val < 2 ∨ 10 ≤ x.val
instance (x : Fin 32) : Decidable (openSlot x) := inferInstanceAs (Decidable (_ ∨ _))
def box : Finset (Fin 32) := {0,10,11,12}

/-- When only b moves, its two core edges force it to remain at 1. -/
theorem force_b : ∀ y : Fin 32, openSlot y → Host false 0 y → Host false 2 y → y = 1 := by decide

theorem restrict_a : ∀ x : Fin 32, openSlot x → Host false x 1 → x ∈ box := by decide

theorem restrict_leaves : ∀ x : Fin 32, x ∈ box → ∀ v : Fin 32, openSlot v →
    Host false x v ∨ Host false v 1 → v ∈ box ∨ v = 1 := by decide

/-- The two groups can occupy at most three sites after either parent moves.
The eight other core images are 2 through 9. Every other leaf may be reassigned. -/
theorem candidate_bound (x y : Fin 32) (hx : openSlot x) (hy : openSlot y)
    (xy : Host false x y) (cy : Host false 2 y) (one : x=0 ∨ y=1)
    (S : Finset (Fin 32)) (allowed : ∀ v ∈ S, openSlot v ∧ v ≠ x ∧ v ≠ y ∧
      (Host false x v ∨ Host false v y)) : S.card ≤ 3 := by
  have fixedB : y = 1 := by
    rcases one with rfl|eq
    · exact force_b y hy xy cy
    · exact eq
  subst y
  have small : S ⊆ box.erase x := by
    intro v hv
    obtain ⟨slot,vx,vy,edge⟩ := allowed v hv
    exact mem_erase.mpr ⟨vx,(restrict_leaves x (restrict_a x hx xy) v slot edge).resolve_right vy⟩
  have bound := card_le_card small
  rw [card_erase_of_mem (restrict_a x hx xy),show box.card=4 by decide] at bound
  exact bound

/-- The fixed background is the eight unchanged positions of the path core. -/
def Frozen (g : Fin 17 ↪ Fin 32) : Prop :=
  ∀ i : Fin 17, 2 ≤ i.val → i.val < 10 → (g i).val = i.val

theorem open_image (g : Fin 17 ↪ Fin 32) (fr : Frozen g) (i : Fin 17)
    (outside : i.val < 2 ∨ 10 ≤ i.val) : openSlot (g i) := by
  unfold openSlot
  by_contra! h
  let j : Fin 17 := ⟨(g i).val,by omega⟩
  have fj := fr j (by exact h.1) (by exact h.2)
  have eq : i = j := g.injective (Fin.ext fj.symm)
  have := congrArg Fin.val eq
  dsimp [j] at this
  omega

def five : Fin 5 ↪ Fin 17 where
  toFun := fun i => ⟨10+i.val,by omega⟩
  inj' := by intro i j eq; apply Fin.ext; have := congrArg Fin.val eq; change 10+i.val=10+j.val at this; omega

theorem no_one_parent_embedding :
    ¬∃ g : Fin 17 ↪ Fin 32, Frozen g ∧ (g 0 = 0 ∨ g 1 = 1) ∧
      ∀ i j, Arc false i j → Host false (g i) (g j) := by
  rintro ⟨g,fr,one,edges⟩
  have two : g 2 = 2 := Fin.ext (fr 2 (by decide) (by decide))
  have xy := edges 0 1 (by decide)
  have cy := edges 2 1 (by decide)
  rw [two] at cy
  have leafEdges : ∀ i : Fin 5, Arc false 0 (five i) ∨ Arc false (five i) 1 := by decide
  let S := univ.map (five.trans g)
  have bound := candidate_bound (g 0) (g 1) (open_image g fr 0 (by decide))
    (open_image g fr 1 (by decide)) xy cy one S (by
    intro v hv
    obtain ⟨i,_,rfl⟩ := mem_map.mp hv
    have ord : 10 ≤ (five i).val := by change 10 ≤ 10+i.val; omega
    refine ⟨open_image g fr (five i) (Or.inr ord),?_,?_,?_⟩
    · intro eq; have h := congrArg Fin.val (g.injective eq); change (five i).val=0 at h; omega
    · intro eq; have h := congrArg Fin.val (g.injective eq); change (five i).val=1 at h; omega
    · exact (leafEdges i).imp (edges _ _) (edges _ _))
  have card : S.card=5 := by simp [S]
  omega

end SumnerLocal.ThreeArmBounds.Pivot.LeafHall.Order17

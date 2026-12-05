import Sumner_HallPinned
import Sumner_TightExit

namespace SumnerLocal.ThreeArmBounds.Pivot.LeafHall.Exchange.Example
open Finset MixedBrooms
open Order17 (Arc Pinned)
set_option maxRecDepth 16000
set_option maxHeartbeats 16000000

def deepRows : List Nat :=
  [8022, 4294959952, 858, 4294967107, 872, 4294967055, 928, 4294966847,
   640, 67107840, 6486, 4438, 342, 1073732949, 2147458389, 4294909269,
   4294843733, 4294712661, 4294450517, 4293926229, 4292877653, 4290780501, 4286586197, 4278197589,
   4261420373, 4227865941, 4160757589, 4026539861, 3758104405, 3221233493, 2147499861, 32597]

def mixedRows : List Nat :=
  [8190, 4294956024, 4294870010, 1023968, 2097128, 4194176, 8388512, 16776704,
   33554048, 49152, 6662, 4614, 516, 1073733135, 2147458061, 4294908929,
   4294843909, 4294712833, 4294450689, 4293926401, 4292877833, 4290780697, 4286586425, 4278197881,
   4261420793, 4227866617, 4160757753, 4026540025, 3758104569, 3221233657, 2147500025, 32761]

def blockedRows : List Nat :=
  [8190, 4294960120, 4294963194, 1044448, 2097128, 4194176, 8388512, 16776704,
   33554048, 67107840, 6146, 4098, 14, 1073732609, 2147458049, 4294908929,
   4294843393, 4294712321, 4294450177, 4293925889, 4292877321, 4290780185, 4286585913, 4278197369,
   4261420281, 4227866105, 4160757753, 4026540025, 3758104569, 3221233657, 2147500025, 32761]

def Host (rows : List Nat) (x y : Fin 32) : Prop := (rows.get! x.val).testBit y.val=true
instance (r : List Nat) : DecidableRel (Host r) := fun _ _ => inferInstanceAs (Decidable (_=true))
abbrev Deep := Host deepRows

abbrev State := Fin 10 → Fin 32
def straight (i : Fin 10) : Fin 32 := ⟨i.val,by omega⟩
def parent (j : Fin 7) : Fin 10 := if j.val<3 then 0 else if j.val<5 then 1 else 9
def edge (i j : Fin 10) : Prop := i.val%2=0 ∧ (i.val+1=j.val ∨ j.val+1=i.val)
instance : DecidableRel edge := fun _ _ => inferInstanceAs (Decidable (_∧_))
def Legal (R : Fin 32 → Fin 32 → Prop) (f : State) : Prop :=
  Function.Injective f ∧ ∀ i j, edge i j → R (f i) (f j)

instance (R) [DecidableRel R] (f : State) : Decidable (Legal R f) :=
  inferInstanceAs (Decidable ((∀ i j, f i=f j → i=j) ∧ ∀ i j, edge i j → R (f i) (f j)))

def fits (R : Fin 32 → Fin 32 → Prop) (f : State) (j : Fin 7) (v : Fin 32) : Prop :=
  (∀ h, f h ≠ v) ∧ (if 3 ≤ j.val ∧ j.val < 5 then R v (f (parent j)) else R (f (parent j)) v)
instance (R) [DecidableRel R] (f : State) (j : Fin 7) (v : Fin 32) : Decidable (fits R f j v) := by
  unfold fits; infer_instance

noncomputable def pools (R) [DecidableRel R] (f : State) (j : Fin 7) := univ.filter (fits R f j)
theorem in_pool (R) [DecidableRel R] (f : State) (j : Fin 7) (v : Fin 32) :
    v ∈ pools R f j ↔ fits R f j v := by simp [pools]

def replacement (z : Fin 32) (i : Fin 10) : Fin 32 :=
  if i=1 then 2 else if i=2 then z else straight i

def compatible (R : Fin 32 → Fin 32 → Prop) (z : Fin 32) : Prop :=
  (z=1 ∨ 10≤z.val) ∧ R z 2 ∧ R z 3
instance (R) [DecidableRel R] (z) : Decidable (compatible R z) := by unfold compatible; infer_instance

theorem tournaments : Tournament Deep ∧ Tournament (Host mixedRows) ∧ Tournament (Host blockedRows) := by
  unfold Tournament
  decide

theorem critical_destinations :
    (∀ z, compatible (Host mixedRows) z ↔ z=13 ∨ z=14) ∧
    (∀ z, compatible (Host blockedRows) z ↔ z=12) := by decide

/-- Given a site choice for each leaf at each eligible exit, get a full matching. -/
theorem seven_of_routes (R) [DecidableRel R] (f : State) (v : Fin 7 → Fin 32)
    (inj : ∀ i j, v i=v j → i=j) (ok : ∀ i, fits R f i (v i)) : 7 ≤ rank (pools R f) := by
  exact (matches_iff _ _).mp ⟨Function.Embedding.refl _,⟨v,inj⟩,fun i => (in_pool _ _ _ _).mpr (ok i)⟩

theorem rank_le_seven (R) [DecidableRel R] (f : State) : rank (pools R f) ≤ 7 := by
  obtain ⟨idx,-⟩ := realizes (pools R f)
  simpa using Fintype.card_le_of_embedding idx

def table {k : ℕ} [Inhabited (Fin k)] (xs : List (Fin k)) {n : ℕ} (i : Fin n) := xs.get! i.val

theorem lower_of_data (R) [DecidableRel R] (f : State) {k : ℕ}
    (ids : Fin k → Fin 7) (v : Fin k → Fin 32)
    (il : ∀ i j, ids i=ids j → i=j) (iv : ∀ i j, v i=v j → i=j)
    (ok : ∀ i, fits R f (ids i) (v i)) : k ≤ rank (pools R f) :=
  (matches_iff _ _).mp ⟨⟨ids,il⟩,⟨v,iv⟩,fun j => (in_pool _ _ _ _).mpr (ok j)⟩

/-- In round 71's C, all twelve possible destinations even share the same
full seven-leaf placement. -/
theorem case_C : ∀ z, compatible Pinned z → rank (pools Pinned (replacement z))=7 := by
  let v : Fin 7 → Fin 32 := table [12,1,11,15,14,13,10]
  have inj : ∀ i j, v i=v j → i=j := by decide
  have good : ∀ z, compatible Pinned z → ∀ i, fits Pinned (replacement z) i (v i) := by decide
  intro z hz
  exact le_antisymm (rank_le_seven _ _) (seven_of_routes _ _ v inj (good z hz))

def middle : State := table [0,1,2,3,4,5,6,8,26,9]

theorem mixed_initial : rank (pools (Host mixedRows) straight)=6 := by
  apply le_antisymm
  · let E : Finset (Fin 7) := {5,6}
    let W : Finset (Fin 32) := {10,11,12,13}
    have data : ∀ i, i ∉ E → ∀ v, fits (Host mixedRows) straight i v → v ∈ W := by decide
    have h := cover_bound (pools (Host mixedRows) straight) E W (fun i hi v hv => data i hi v ((in_pool _ _ _ _).mp hv))
    exact h.trans (by decide)
  · exact lower_of_data _ _ (table [0,1,2,3,5,6]) (table [12,11,10,13,15,14]) (by decide) (by decide) (by decide)

theorem mixed_13 : rank (pools (Host mixedRows) (replacement 13))=7 := by
  apply le_antisymm
  · exact rank_le_seven _ _
  · exact lower_of_data _ _ (table [0,1,2,3,4,5,6]) (table [12,1,11,10,16,15,14]) (by decide) (by decide) (by decide)

theorem mixed_14 : rank (pools (Host mixedRows) (replacement 14))=6 := by
  apply le_antisymm
  · let E : Finset (Fin 7) := {0,1,2,3,4}
    let W : Finset (Fin 32) := {15}
    have data : ∀ i, i ∉ E → ∀ v, fits (Host mixedRows) (replacement 14) i v → v ∈ W := by decide
    have h := cover_bound (pools (Host mixedRows) (replacement 14)) E W (fun i hi v hv => data i hi v ((in_pool _ _ _ _).mp hv))
    exact h.trans (by decide)
  · exact lower_of_data _ _ (table [0,1,2,3,4,5]) (table [12,1,11,13,10,15]) (by decide) (by decide) (by decide)

theorem blocked_initial : rank (pools (Host blockedRows) straight)=5 := by
  apply le_antisymm
  · let E : Finset (Fin 7) := {5,6}
    let W : Finset (Fin 32) := {10,11,12}
    have data : ∀ i, i ∉ E → ∀ v, fits (Host blockedRows) straight i v → v ∈ W := by decide
    have h := cover_bound (pools (Host blockedRows) straight) E W (fun i hi v hv => data i hi v ((in_pool _ _ _ _).mp hv))
    exact h.trans (by decide)
  · exact lower_of_data _ _ (table [0,1,2,5,6]) (table [12,11,10,14,13]) (by decide) (by decide) (by decide)

theorem blocked_12 : rank (pools (Host blockedRows) (replacement 12))=5 := by
  apply le_antisymm
  · let E : Finset (Fin 7) := {0,1,2,5,6}
    let W : Finset (Fin 32) := ∅
    have data : ∀ i, i ∉ E → ∀ v, fits (Host blockedRows) (replacement 12) i v → v ∈ W := by decide
    have h := cover_bound (pools (Host blockedRows) (replacement 12)) E W (fun i hi v hv => data i hi v ((in_pool _ _ _ _).mp hv))
    exact h.trans (by decide)
  · exact lower_of_data _ _ (table [0,1,2,5,6]) (table [11,10,1,14,13]) (by decide) (by decide) (by decide)

theorem deep_initial : rank (pools Deep straight)=5 := by
  apply le_antisymm
  · let E : Finset (Fin 7) := {5,6}
    let W : Finset (Fin 32) := {10,11,12}
    have data : ∀ i, i ∉ E → ∀ v, fits Deep straight i v → v ∈ W := by decide
    have h := cover_bound (pools Deep straight) E W (fun i hi v hv => data i hi v ((in_pool _ _ _ _).mp hv))
    exact h.trans (by decide)
  · exact lower_of_data _ _ (table [0,1,2,5,6]) (table [12,11,10,14,13]) (by decide) (by decide) (by decide)

theorem deep_middle : rank (pools Deep middle)=6 := by
  apply le_antisymm
  · let E : Finset (Fin 7) := {5,6}
    let W : Finset (Fin 32) := {7,10,11,12}
    have data : ∀ i, i ∉ E → ∀ v, fits Deep middle i v → v ∈ W := by decide
    have h := cover_bound (pools Deep middle) E W (fun i hi v hv => data i hi v ((in_pool _ _ _ _).mp hv))
    exact h.trans (by decide)
  · exact lower_of_data _ _ (table [0,1,2,3,5,6]) (table [12,11,10,7,14,13]) (by decide) (by decide) (by decide)

/-- The single vacant label is 2. Label 1 plays at 2, making site 1 free.
No leaf is attached to the absent label. -/
def provisionalFits (R : Fin 32 → Fin 32 → Prop) (j : Fin 7) (v : Fin 32) : Prop :=
  (v=1 ∨ 10≤v.val) ∧ (if j.val<3 then R 0 v else if j.val<5 then R v 2 else R 9 v)
instance (R) [DecidableRel R] (j) (v) : Decidable (provisionalFits R j v) := by
  unfold provisionalFits; infer_instance
noncomputable def beforeClose (R) [DecidableRel R] (j : Fin 7) := univ.filter (provisionalFits R j)

theorem critical_provisional :
    rank (beforeClose (Host mixedRows))=7 ∧ rank (beforeClose (Host blockedRows))=6 := by
  let im : Fin 7 → Fin 32 := table [12,1,11,10,16,15,14]
  let lab : Fin 6 → Fin 7 := table [0,1,2,3,5,6]
  let loc : Fin 6 → Fin 32 := table [11,10,1,12,14,13]
  have hi : ∀ i j, im i=im j → i=j := by decide
  have hl : ∀ i j, lab i=lab j → i=j := by decide
  have hv : ∀ i j, loc i=loc j → i=j := by decide
  have mixed : ∀ i, provisionalFits (Host mixedRows) i (im i) := by decide
  have blocked : ∀ i, provisionalFits (Host blockedRows) (lab i) (loc i) := by decide
  constructor
  · apply le_antisymm
    · obtain ⟨idx,-⟩ := realizes (beforeClose (Host mixedRows))
      simpa using Fintype.card_le_of_embedding idx
    · exact (matches_iff _ _).mp ⟨Function.Embedding.refl _,⟨im,hi⟩,
        fun j => mem_filter.mpr ⟨mem_univ _,mixed j⟩⟩
  · apply le_antisymm
    · let E : Finset (Fin 7) := {0,1,2,5,6}
      let W : Finset (Fin 32) := {12}
      have h : ∀ i, i ∉ E → ∀ v, provisionalFits (Host blockedRows) i v → v ∈ W := by decide
      exact (cover_bound (beforeClose (Host blockedRows)) E W (fun i hi v hv =>
        h i hi v (mem_filter.mp hv).2)).trans (by decide)
    · exact (matches_iff _ _).mp ⟨⟨lab,hl⟩,⟨loc,hv⟩,fun i => mem_filter.mpr ⟨mem_univ _,blocked i⟩⟩

/-- Each geometric destination really closes the core, including its links
to the original positions of 0 and 3. -/
theorem named_legal :
    (∀ z, compatible Order17.Pinned z → Legal Order17.Pinned (replacement z)) ∧
    (∀ z, compatible (Host mixedRows) z → Legal (Host mixedRows) (replacement z)) ∧
    (∀ z, compatible (Host blockedRows) z → Legal (Host blockedRows) (replacement z)) ∧
    Legal Deep straight := by
  decide

def copyDeep : Fin 17 → Fin 32 := table [7,1,2,3,4,5,6,8,26,9,15,14,13,12,0,11,10]

theorem deep_full : Function.Injective copyDeep ∧
    ∀ i j, Order17.Arc false i j → Deep (copyDeep i) (copyDeep j) := by
  change (∀ i j, copyDeep i=copyDeep j → i=j) ∧ _
  decide

end SumnerLocal.ThreeArmBounds.Pivot.LeafHall.Exchange.Example

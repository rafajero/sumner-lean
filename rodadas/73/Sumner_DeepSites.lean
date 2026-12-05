import Sumner_RouteSearch
import Sumner_DistantMoves

namespace SumnerLocal.ThreeArmBounds.Pivot.LeafHall.Exchange.Example.DeepSites
open Finset Sites MixedBrooms.Attachment.Graft
set_option maxRecDepth 16000
set_option maxHeartbeats 16000000

def direction (l : Fin 7) : Bool := decide (¬(3 ≤ l.val ∧ l.val < 5))
def sees (l : Fin 7) (v : Fin 32) : Prop :=
  if 3 ≤ l.val ∧ l.val < 5 then Deep v (straight (parent l)) else Deep (straight (parent l)) v
instance (l v) : Decidable (sees l v) := by unfold sees; infer_instance

def core : Fin 10 ↪ Fin 32 := ⟨straight,named_legal.2.2.2.1⟩
noncomputable abbrev old := pools Deep straight
theorem sign_eq (l : Fin 7) (v : Fin 32) :
    orient Deep (direction l) (core (parent l)) v ↔ sees l v := by
  by_cases h : 3 ≤ l.val ∧ l.val < 5 <;> simp [orient,direction,sees,core,h]

theorem old_board : board Deep parent direction core=old := by
  funext l; ext v
  rw [board,mem_candidates,mem_free,sign_eq,in_pool]
  rfl

private def labels5 : Fin 5 ↪ Fin 7 := ⟨table [0,1,2,5,6],by decide⟩
private def sites5 : Fin 5 ↪ Fin 32 := ⟨table [12,11,10,14,13],by decide⟩
private theorem valid5 (j : Fin 5) : sites5 j ∈ old (labels5 j) := by
  apply (in_pool _ _ _ _).mpr
  exact (by decide : ∀ i : Fin 5, fits Deep straight (labels5 i) (sites5 i)) j

/-- Exactly five labelled leaves are reached in the original alternating search. -/
theorem deep_reaches (l : Fin 7) : Alternates old labels5 sites5 l ↔ l.val<5 := by
  constructor
  · intro hit
    induction hit with
    | root free =>
      exact (by decide : ∀ u : Fin 7, (∀ j, labels5 j ≠ u) → u.val<5) _ free
    | step _ j edge ih =>
      exact (by decide : ∀ u : Fin 7, u.val<5 → ∀ j, fits Deep straight u (sites5 j) →
        (labels5 j).val<5) _ ih j ((in_pool _ _ _ _).mp edge)
  · intro small
    have data : ∀ u : Fin 7, u.val<5 → (∀ j, labels5 j ≠ u) ∨
        ∃ r : Fin 7, (∀ j, labels5 j ≠ r) ∧ ∃ j, labels5 j=u ∧ fits Deep straight r (sites5 j) := by decide
    rcases data l small with root | ⟨r,root,j,rfl,edge⟩
    · exact .root root
    · exact .step (.root root) j ((in_pool _ _ _ _).mpr edge)

private theorem occupied (q : Fin 10) (l : Fin 7) : straight q ∉ old l := by
  intro h; exact ((in_pool _ _ _ _).mp h).1 q rfl

/-- In the frozen-parent relaxation all ten occupied sites, including 7, are useful. -/
theorem every_origin (q : Fin 10) : rank (releaseSite old (straight q) (fun l => sees l (straight q)))=6 := by
  have upper := one_site_bound old (straight q) (fun l => sees l (straight q)) (occupied q)
  rw [deep_initial] at upper
  have fresh (j) : sites5 j ≠ straight q := fun eq => occupied q _ (eq ▸ valid5 j)
  obtain ⟨l,small,allowed⟩ := (by decide : ∀ x : Fin 10, ∃ u : Fin 7, u.val<5 ∧ sees u (straight x)) q
  have lower := (useful_iff old labels5 sites5 valid5 deep_initial (straight q) fresh (fun u => sees u (straight q))).mpr
    ⟨l,(deep_reaches l).mpr small,allowed⟩
  exact le_antisymm upper lower

private def destSites (z : Fin 32) (j : Fin 5) : Fin 32 :=
  table [12,11,10,if z=14 then 16 else 14,if z=13 then 15 else 13] j

/-- For every occupied origin and each of the 22 free destinations this
predicts exactly when the *leaf* matching gains. Core legality is tested separately. -/
theorem pair_table (q : Fin 10) (z : Fin 32) (freeZ : 10 ≤ z.val) :
    5 < rank (drop (releaseSite old (straight q) (fun l => sees l (straight q))) z) ↔ 13 ≤ z.val := by
  have diff : straight q ≠ z := fun eq => by
    have h := congrArg Fin.val eq; change q.val=z.val at h; omega
  by_cases high : 13 ≤ z.val
  · have data : ∀ y : Fin 32, 13 ≤ y.val →
        (∀ i j, destSites y i=destSites y j → i=j) ∧
        (∀ i, destSites y i ≠ y ∧ fits Deep straight (labels5 i) (destSites y i)) ∧
        ∀ u : Fin 7, u.val<5 → (∀ j, labels5 j ≠ u) ∨
          ∃ r : Fin 7, (∀ j, labels5 j ≠ r) ∧ ∃ j, labels5 j=u ∧ fits Deep straight r (destSites y j) := by decide
    obtain ⟨inj,ok,paths⟩ := data z high
    let b : Fin 5 ↪ Fin 32 := ⟨destSites z,inj⟩
    have valid (j) : b j ∈ drop old z (labels5 j) :=
      (mem_drop _ _ _ _).mpr ⟨(ok j).1,(in_pool _ _ _ _).mpr (ok j).2⟩
    have best : rank (drop old z)=5 := le_antisymm ((delete_bounds old z).2.trans_eq deep_initial)
      ((matches_iff _ _).mp ⟨labels5,b,valid⟩)
    obtain ⟨l,small,allowed⟩ := (by decide : ∀ x : Fin 10, ∃ u : Fin 7, u.val<5 ∧ sees u (straight x)) q
    have hit : Alternates (drop old z) labels5 b l := by
      rcases paths l small with root | ⟨r,root,j,rfl,edge⟩
      · exact .root root
      · exact .step (.root root) j ((mem_drop _ _ _ _).mpr ⟨(ok j).1,(in_pool _ _ _ _).mpr edge⟩)
    have yes := (gain_at_exit old (straight q) z (fun u => sees u (straight q)) (occupied q) diff labels5 b valid best).mpr
      ⟨deep_initial.symm,l,hit,allowed⟩
    exact ⟨fun _ => high,fun _ => deep_initial ▸ yes⟩
  · let E : Finset (Fin 7) := {5,6}
    let W : Finset (Fin 32) := {10,11,12}
    have limited : ∀ l, l ∉ E → ∀ v, fits Deep straight l v → v ∈ W := by decide
    have upper := cover_bound (drop old z) E (W.erase z) (fun l hl v hv =>
      mem_erase.mpr ⟨((mem_drop _ _ _ _).mp hv).1,limited l hl v
        ((in_pool _ _ _ _).mp ((mem_drop _ _ _ _).mp hv).2)⟩)
    have size : ∀ y : Fin 32, 10 ≤ y.val → y.val<13 → (W.erase y).card+E.card=4 := by decide
    rw [size z freeZ (by omega)] at upper
    have closed (l) : straight q ∉ drop old z l := fun h => occupied q l ((mem_drop _ _ _ _).mp h).2
    have cap := one_site_bound (drop old z) (straight q) (fun l => sees l (straight q)) closed
    rw [commute old (straight q) z _ diff]
    omega

def chosen (q : Fin 10) : List (Fin 10) × Fin 32 :=
  match q.val with
  | 2 => ([7,8],26) | 3 => ([4,7,8],26) | 4 => ([7,8],26) | 5 => ([4,7,8,6],13)
  | 6 => ([4,7,8],26) | 7 => ([8],26) | _ => ([3,6,7],13)

/-- A certified six-leaf extension for every parent-free origin, at exactly
the explicit site images specified by its simultaneous displacement chain. -/
theorem seven_routes (q : Fin 10) (hq : 2 ≤ q.val ∧ q.val ≤ 8) :
    ∃ g : Fin 10 ↪ Fin 32, (∀ i, g i=place straight q (chosen q).1 (chosen q).2 i) ∧
      ∃ idx : Fin 6 ↪ Fin 7, Extends edge Deep (parent ∘ idx) (direction ∘ idx) g := by
  have data : ∀ u : Fin 10, 2 ≤ u.val ∧ u.val ≤ 8 →
      (13 ≤ (chosen u).2.val) ∧ (∀ i, straight i ≠ (chosen u).2) ∧ (∀ l, parent l ≠ u) ∧
      (∀ w ∈ (chosen u).1, ∀ l, parent l ≠ w) ∧
      (∀ i j, edge i j → Deep (place straight u (chosen u).1 (chosen u).2 i)
        (place straight u (chosen u).1 (chosen u).2 j)) := by decide
  obtain ⟨high,freeZ,first,safe,edges⟩ := data q hq
  obtain ⟨g,positions,legal,eq⟩ := place_core edge Deep parent direction core q
    (chosen q).1 (chosen q).2 ((mem_free _ _).mpr freeZ) first safe edges
  refine ⟨g,positions,(partial_iff edge Deep parent direction g legal 6).mp ?_⟩
  rw [eq,old_board]
  have allows : (fun l => orient Deep (direction l) (core (parent l)) (core q)) =
      (fun l => sees l (straight q)) := by funext l; exact propext (sign_eq _ _)
  rw [allows]
  exact (pair_table q _ (by omega)).mpr high

end SumnerLocal.ThreeArmBounds.Pivot.LeafHall.Exchange.Example.DeepSites

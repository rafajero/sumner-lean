import Sumner_ReleasedSites
import Sumner_DistantMoves

namespace SumnerLocal.ThreeArmBounds.Pivot.LeafHall.Exchange.Example.SecondMove
open Finset Sites
set_option maxRecDepth 65536
set_option maxHeartbeats 24000000
set_option synthInstance.maxSize 2048

/-- After sending 7 to 8 and 8 to t, release site 5 by sending 5 to 6 and 6 to z. -/
def after (t z : Fin 32) : State := place (far t) 5 [6] z

def leaves (z : Fin 32) : Fin 7 → Fin 32 :=
  table [12,11,10,7,5,if z=14 then 15 else 14,if z=13 then 15 else 13]

def full (t z : Fin 32) : Fin 17 → Fin 32 :=
  table [0,1,2,3,4,6,z,8,t,9,12,11,10,7,5,if z=14 then 15 else 14,if z=13 then 15 else 13]

theorem first_placement (t : Fin 32) : place straight 7 [8] t=far t := by
  have h : ∀ u : Fin 32, ∀ i, place straight 7 [8] u i=far u i := by decide
  exact funext (h t)

theorem middle_eq : middle=far 26 := by funext i; revert i; decide

/-- The displayed full copy restricts to precisely the two successive chains. -/
theorem restriction (t z : Fin 32) (i : Fin 10) :
    full t z ⟨i.val,by omega⟩=after t z i := by
  have h : ∀ a b : Fin 32, ∀ j : Fin 10, full a b ⟨j.val,by omega⟩=after a b j := by decide
  exact h t z i

theorem fixed_parents : ∀ t z : Fin 32, after t z 0=0 ∧ after t z 1=1 ∧ after t z 9=9 := by
  decide

private theorem geometry : ∀ t z : Fin 32, 26≤t.val → 13≤z.val → t≠z →
    Legal Deep (after t z) := by decide

theorem all_second_gains (t z : Fin 32) (first : 26≤t.val) (last : 13≤z.val) (distinct : t≠z) :
    Legal Deep (after t z) ∧ rank (pools Deep (after t z))=7 := by
  have distinctLeaves : ∀ v : Fin 32, ∀ i j, leaves v i=leaves v j → i=j := by decide
  have fitsAll : ∀ a b : Fin 32, 26≤a.val → 13≤b.val → a≠b →
      ∀ j, fits Deep (after a b) j (leaves b j) := by decide
  exact ⟨geometry t z first last distinct,le_antisymm (rank_le_seven _ _)
    (seven_of_routes _ _ _ (distinctLeaves z) (fitsAll t z first last distinct))⟩

/-- These injections preserve all sixteen arcs of the actual seventeen-vertex tree. -/
theorem full_copies : ∀ t z : Fin 32, 26≤t.val → 13≤z.val → t≠z →
    (∀ i j, full t z i=full t z j → i=j) ∧
    (∀ i j, Order17.Arc false i j → Deep (full t z i) (full t z j)) := by decide

def oldLeaf : Fin 6 → Fin 17 := table [10,11,12,13,15,16]
def oldSite : Fin 6 → Fin 32 := table [12,11,10,7,14,13]

/-- For example choose t=26 and z=16. The six old leaves stay at their
specific old sites and the missing leaf 14 occupies the newly released site 5. -/
theorem preserves_six : ∀ t z : Fin 32, 15≤z.val →
    (∀ j, full t z (oldLeaf j)=oldSite j) ∧ full t z 14=5 := by decide

theorem stages : rank (pools Deep straight)=5 ∧ rank (pools Deep middle)=6 ∧
    rank (pools Deep (place middle 5 [6] 16))=7 := by
  exact ⟨deep_initial,deep_middle,by rw [middle_eq]; exact (all_second_gains 26 16 (by decide)
    (by decide) (by decide)).2⟩

/-- A shared Hall cut for the five leaves attached to the first two parents. -/
noncomputable def smallRoom (g : State) : Finset (Fin 32) :=
  univ.filter (fun v => v.val<13 ∧ ∀ i, g i≠v)

theorem five_leaf_cut (g : State) (zero : g 0=0) (one : g 1=1) :
    rank (pools Deep g) ≤ (smallRoom g).card+2 := by
  let E : Finset (Fin 7) := {5,6}
  have region : ∀ v : Fin 32, Deep 0 v ∨ Deep v 1 → v.val<13 := by decide
  have groups : ∀ l : Fin 7, l∉E →
      ((3≤l.val ∧ l.val<5) ∧ parent l=1) ∨ (¬(3≤l.val ∧ l.val<5) ∧ parent l=0) := by decide
  have upper := cover_bound (pools Deep g) E (smallRoom g) (by
    intro l hl v hv
    obtain ⟨vacant,arc⟩ := (in_pool _ _ _ _).mp hv
    refine mem_filter.mpr ⟨mem_univ _,region v ?_,vacant⟩
    rcases groups l hl with ⟨sgn,p⟩ | ⟨sgn,p⟩
    · rw [if_pos sgn,p,one] at arc
      exact Or.inr arc
    · rw [if_neg sgn,p,zero] at arc
      exact Or.inl arc)
  have ecard : E.card=2 := by decide
  simpa only [ecard] using upper

def movable (q : Fin 10) : Prop := 2≤q.val ∧ q.val≤8
instance (q) : Decidable (movable q) := by unfold movable; infer_instance
def available (z : Fin 32) : Prop := (z=7 ∨ 10≤z.val) ∧ z≠26
instance (z) : Decidable (available z) := by unfold available; infer_instance

theorem available_iff : ∀ z : Fin 32, available z ↔ ∀ i, middle i≠z := by decide

private def coreArcs : List (Fin 10 × Fin 10) := [(0,1),(2,1),(2,3),(4,3),(4,5),(6,5),(6,7),(8,7),(8,9)]
private noncomputable def test (g : State) : Bool := coreArcs.all (fun e => decide (Deep (g e.1) (g e.2)))
private theorem tested (g : State) (h : Legal Deep g) : test g=true := by
  have data : ∀ a ∈ coreArcs, edge a.1 a.2 := by decide
  exact List.all_eq_true.mpr (fun a ha => decide_eq_true (h.2 _ _ (data a ha)))

private theorem cut_one : ∀ q z, movable q → available z → test (place middle q [] z)=true →
    (smallRoom (place middle q [] z)).card≤4 := by decide
private theorem cut_two : ∀ q w z, movable q → movable w → q≠w → available z →
    test (place middle q [w] z)=true → 5≤(smallRoom (place middle q [w] z)).card →
    q=5 ∧ w=6 ∧ 13≤z.val := by decide

theorem single_bound (q : Fin 10) (z : Fin 32) (mobile : movable q) (freeSite : available z)
    (legal : Legal Deep (place middle q [] z)) : rank (pools Deep (place middle q [] z))≤6 := by
  have fixed : ∀ a b, movable a → place middle a [] b 0=0 ∧ place middle a [] b 1=1 := by decide
  obtain ⟨zero,one⟩ := fixed q z mobile
  have upper := five_leaf_cut _ zero one
  have room := cut_one q z mobile freeSite (tested _ legal)
  omega

/-- Exact classification of the shortest successful chains from the middle placement. -/
theorem two_iff (q w : Fin 10) (z : Fin 32) (mq : movable q) (mw : movable w)
    (different : q≠w) (freeSite : available z) :
    (Legal Deep (place middle q [w] z) ∧ rank (pools Deep (place middle q [w] z))=7) ↔
      q=5 ∧ w=6 ∧ 13≤z.val := by
  constructor
  · rintro ⟨legal,seven⟩
    have fixed : ∀ a b c, movable a → movable b →
        place middle a [b] c 0=0 ∧ place middle a [b] c 1=1 := by decide
    obtain ⟨zero,one⟩ := fixed q w z mq mw
    have upper := five_leaf_cut _ zero one
    exact cut_two q w z mq mw different freeSite (tested _ legal) (by omega)
  · rintro ⟨rfl,rfl,last⟩
    rw [middle_eq]
    exact all_second_gains 26 z (by decide) last freeSite.2.symm

end SumnerLocal.ThreeArmBounds.Pivot.LeafHall.Exchange.Example.SecondMove

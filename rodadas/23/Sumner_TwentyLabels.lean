import Sumner_TwoSiteFamily

namespace SumnerLocal.MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed.SecondSite
open Graft

/-- 0..6 = g,p,c,y,a,b,z; 7..12 = u₁,u₂,u₃,v,w,h.
13..16 point to h, 17→v→18, and 19→u₂. -/
noncomputable def targetArcs : List (Fin 20 × Fin 20) :=
  [(1,0),(3,0),(1,2),(4,2),(5,2),(2,6),(0,7),(7,8),(8,9),(9,10),
   (11,10),(12,11),(13,12),(14,12),(15,12),(16,12),(17,10),(10,18),(19,8)]

private noncomputable abbrev Positions := (Fin 4 ⊕ Fin 0) ⊕ (Unit ⊕ ((Fin 1 ⊕ Fin 1) ⊕ (Bool ⊕ Labels)))
private noncomputable abbrev old (l : Labels) : Positions := .inr (.inr (.inr (.inr l)))
private noncomputable abbrev bend (b : Bool) : Positions := .inr (.inr (.inr (.inl b)))
private noncomputable abbrev hubPos : Positions := .inr (.inl ())
private noncomputable abbrev leaf (i : Fin 4) : Positions := .inl (.inl i)
private noncomputable def numbering : Fin 20 ↪ Positions :=
  ⟨[old (onSpine 2),old (onSpine 0),old (onStar 0),old (onSpine 1),old (onStar 1),
    old (onStar 2),old (onStar 3),old (onSpine 3),old (onSpine 4),old (onSpine 5),
    bend true,bend false,hubPos,leaf 0,leaf 1,leaf 2,leaf 3,
    .inr (.inr (.inl (.inl 0))),.inr (.inr (.inl (.inr 0))),old (onSpine 6)].get,by decide⟩

private noncomputable abbrev Aux := (Fin 1 ⊕ Fin 1) ⊕ (Bool ⊕ Labels)

private noncomputable def edge (a b : Positions) : Prop :=
  a.elim (fun leafPos => leafPos.elim
    (fun _ => b.elim (fun _ => False) (fun s => s.elim (fun _ => True) (fun _ => False)))
    Fin.elim0)
    (fun h => b.elim (fun _ => False) (fun k => h.elim
      (fun _ => k.elim (fun _ => False) (fun t => t = (twoSite 1 1).root))
      (fun s => k.elim (fun _ => False) (fun t => (twoSite 1 1).arc s t))))

private noncomputable def listed {α : Type} [DecidableEq α] (x : α) (ys : List α) : Bool :=
  ys.any (fun y => decide (x = y))

private theorem listed_iff {α : Type} [DecidableEq α] (x : α) (l : List α) :
    listed x l = true ↔ x ∈ l := by
  induction l with
  | nil => simp [listed]
  | cons _ _ ih => simp [listed,ih]

private noncomputable def bodyArcs : List (Labels × Labels) :=
  [(onSpine 0,onSpine 2),(onSpine 1,onSpine 2),(onSpine 2,onSpine 3),
        (onSpine 3,onSpine 4),(onSpine 4,onSpine 5),(onSpine 6,onSpine 4),(onSpine 0,onStar 0),
        (onStar 1,onStar 0),(onStar 2,onStar 0),(onStar 0,onStar 3)]

private noncomputable def isBend (b : Bool) (z : Bool ⊕ Labels) : Bool :=
  z.elim (fun k => decide (k = b)) (fun _ => false)

private noncomputable def taggedBody (a b : Aux) : Bool :=
  a.elim
    (fun l => l.elim (fun _ => b.elim (fun _ => false) (isBend true)) (fun _ => false))
    (fun s => b.elim
      (fun l => l.elim (fun _ => false) (fun _ => isBend true s))
      (fun t => s.elim (fun k => !k && isBend true t)
        (fun i => t.elim (fun k => k && decide (i = onSpine 5)) (fun j => listed (i,j) bodyArcs))))

private noncomputable def tagged (a b : Positions) : Bool :=
  a.elim (fun leafPos => leafPos.elim
    (fun _ => b.elim (fun _ => false) (fun s => s.elim (fun _ => true) (fun _ => false)))
    Fin.elim0)
    (fun h => b.elim (fun _ => false) (fun k => h.elim
      (fun _ => k.elim (fun _ => false) (fun t => t.elim (fun _ => false) (isBend false)))
      (fun s => k.elim (fun _ => false) (taggedBody s))))

private theorem body_spec (x y : Labels) : arm.arc x y ↔ listed (x,y) bodyArcs = true := by
  change (x,y) ∈ bodyArcs ↔ _
  exact (listed_iff _ _).symm

set_option maxHeartbeats 600000 in
private theorem tagged_spec (a b : Positions) : edge a b ↔ tagged a b = true := by
  rcases a with (i|i)|(_|((i|i)|(h|s))) <;> rcases b with (j|j)|(_|((j|j)|(k|t))) <;>
    (try cases h) <;> (try cases k) <;> simp [edge,tagged,taggedBody,isBend,twoSite,shape,extend,orient,← body_spec,show arm.root = onSpine 5 from rfl]
  all_goals exact Fin.elim0 i

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
/-- Check all 400 ordered pairs, including nonedges, against the nested construction. -/
theorem exact_labels : ∀ i j : Fin 20, (i,j) ∈ targetArcs ↔ edge (numbering i) (numbering j) := by
  have test : ∀ i j : Fin 20, listed (i,j) targetArcs = true ↔ tagged (numbering i) (numbering j) = true := by decide
  intro i j
  simpa only [listed_iff] using (test i j).trans (tagged_spec _ _).symm

/-- A direct statement of the specific tree theorem with all 19 arcs named. -/
theorem labelled_twenty {V : Type} [Fintype V] (R : V → V → Prop) (ht : Tournament R)
    (room : 25 ≤ Fintype.card V) :
    ∃ f : Fin 20 ↪ V, ∀ i j, (i,j) ∈ targetArcs → R (f i) (f j) := by
  obtain ⟨f,inside,_,entry,arcs⟩ := twenty_in_twentyfive R ht room
  have preserves (a b : Positions) (he : edge a b) : R (f a) (f b) := by
    cases a with
    | inl side =>
      cases side with
      | inl i =>
        cases b with
        | inl _ => exact False.elim he
        | inr body =>
          cases body with
          | inl u => cases u; exact inside i
          | inr _ => exact False.elim he
      | inr i => exact Fin.elim0 i
    | inr left =>
      cases b with
      | inl _ => cases left <;> exact False.elim he
      | inr right =>
        cases left with
        | inl h =>
          cases h; cases right with
          | inl _ => exact False.elim he
          | inr b => change b = (twoSite 1 1).root at he; subst b; exact entry
        | inr a =>
          cases right with
          | inl _ => exact False.elim he
          | inr b => exact arcs a b he
  exact ⟨numbering.trans f,fun i j h => preserves _ _ ((exact_labels i j).mp h)⟩

end SumnerLocal.MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed.SecondSite

import Sumner_AttachmentSharp

namespace SumnerLocal.MixedBrooms.Attachment.Examples
open Finset

/-- Necessary degree tests after assigning the parent, centre and extra leaf. -/
private abbrev Possible {V : Type} [Fintype V] [DecidableEq V] (R T : V → V → Prop)
    [DecidableRel R] (g : V) : Prop :=
  ∃ p, R p g ∧ ∃ c, R p c ∧ c ≠ g ∧ ∃ y, T y g ∧ y ≠ p ∧ y ≠ c ∧ y ≠ g ∧
    2 ≤ (univ.filter (fun x => x ≠ p ∧ x ≠ g ∧ x ≠ y ∧ R x c)).card ∧
    1 ≤ (univ.filter (fun x => x ≠ p ∧ x ≠ g ∧ x ≠ y ∧ R c x)).card

private theorem necessary {V : Type} [Fintype V] [DecidableEq V] {R T : V → V → Prop}
    [DecidableRel R] (ht : Tournament R) {I O : Finset V} {g y : V} (ty : T y g)
    (hy : y ∈ I ∨ y ∈ O) (copy : MixedCentre.At R 2 1 (fun v => v ∉ I ∧ v ∉ O) g) :
    Possible R T g := by
  obtain ⟨p,c,L,K,dp,dc,dg,cg,pc,pg,cl,ck,hin,hout⟩ := copy
  have avoid {v : V} (h : v ∉ I ∧ v ∉ O) : v ≠ y := by
    rintro rfl; exact hy.elim h.1 h.2
  refine ⟨p,pg,c,pc,cg,y,ty,(avoid dp).symm,(avoid dc).symm,(avoid dg).symm,?_,?_⟩
  · rw [← cl]
    apply card_le_card
    intro z hz
    obtain ⟨ok,zp,zg,zc⟩ := hin _ hz
    exact mem_filter.mpr ⟨mem_univ _,zp,zg,avoid ok,zc⟩
  · rw [← ck]
    apply card_le_card
    intro z hz
    obtain ⟨ok,zg,cz⟩ := hout _ hz
    exact mem_filter.mpr ⟨mem_univ _,fun e => ((ht _ _).mp pc).2 (e ▸ cz),zg,avoid ok,cz⟩

private abbrev arc {n : ℕ} (rows : List ℕ) (u v : Fin n) : Prop :=
  (rows.getD u.val 0).testBit v.val = true

private abbrev inward (u v : Fin 7) := arc [46,60,120,112,97,0,35] u v
private abbrev outward (u v : Fin 8) := arc [118,124,248,241,96,64,0,115] u v

set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

/-- A seven-vertex tournament with five simultaneously bad incoming-leaf marks. -/
theorem seven_inward : ∃ (R : Fin 7 → Fin 7 → Prop) (M : Finset (Fin 7)),
    Tournament R ∧ M.card = 5 ∧ ∀ g ∈ M, ¬ At R 2 1 1 0 g := by
  let M : Finset (Fin 7) := {0,1,2,3,4}
  have law : Tournament inward := by unfold Tournament; decide
  have cert : ∀ g ∈ M, ¬ Possible inward inward g := by decide
  refine ⟨inward,M,law,by decide,?_⟩
  rintro g hg ⟨I,O,ci,_,_,hin,_,branch⟩
  obtain ⟨y,hy⟩ := card_pos.mp (show 0 < I.card by omega)
  exact cert g hg (necessary law (hin _ hy) (Or.inl hy) branch)

/-- An eight-vertex tournament with three simultaneously bad outgoing-leaf marks. -/
theorem eight_outward : ∃ (R : Fin 8 → Fin 8 → Prop) (M : Finset (Fin 8)),
    Tournament R ∧ M.card = 3 ∧ ∀ g ∈ M, ¬ At R 2 1 0 1 g := by
  let M : Finset (Fin 8) := {4,5,6}
  have law : Tournament outward := by unfold Tournament; decide
  have cert : ∀ g ∈ M, ¬ Possible outward (fun y g => outward g y) g := by decide
  refine ⟨outward,M,law,by decide,?_⟩
  rintro g hg ⟨I,O,_,co,_,_,hout,branch⟩
  obtain ⟨y,hy⟩ := card_pos.mp (show 0 < O.card by omega)
  exact cert g hg (necessary law (T := fun y g => outward g y) (hout _ hy) (Or.inr hy) branch)

end SumnerLocal.MixedBrooms.Attachment.Examples

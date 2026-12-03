import Sumner_SevenIn
import Sumner_SevenOut
import Sumner_EightIn
import Sumner_EightOut
import Sumner_NineOut

namespace SumnerLocal.MixedBrooms.Attachment.Cover
open Finset

/-- On hosts of exactly n vertices, every set with at least m marks works. -/
def AtOrder (d : Bool) (n m : ℕ) : Prop :=
  ∀ (V : Type) [Fintype V] (R : V → V → Prop), Tournament R → Fintype.card V = n →
    ∀ M : Finset V, m ≤ M.card → Goal R M d

-- Reuse the row matrix of round 14's seven-vertex incoming example.
-- It also obstructs four outgoing marks, with a different marked set.
private abbrev rowArc (u v : Fin 7) : Prop :=
  (([46,60,120,112,97,0,35] : List ℕ).getD u.val 0).testBit v.val = true

private noncomputable def freeSlots (g p y c : Fin 7) (outgoing : Bool) :=
  univ.filter (fun x => x ≠ g ∧ x ≠ p ∧ x ≠ y ∧
    (if outgoing then rowArc c x else rowArc x c))

theorem seven_outward_lower : ∃ (R : Fin 7 → Fin 7 → Prop) (M : Finset (Fin 7)),
    Tournament R ∧ M.card = 4 ∧ ∀ g ∈ M, ¬ At R 2 1 0 1 g := by
  let M : Finset (Fin 7) := {1,2,3,5}
  have ht : Tournament rowArc := by unfold Tournament; decide
  have obstruction : ∀ g ∈ M, ∀ p, rowArc p g → ∀ c, rowArc p c → c ≠ g →
      ∀ y, rowArc g y → y ≠ p → y ≠ c → y ≠ g →
      ¬ (2 ≤ (freeSlots g p y c false).card ∧ 1 ≤ (freeSlots g p y c true).card) := by decide
  refine ⟨rowArc,M,ht,by decide,?_⟩
  rintro g hg ⟨_,O,_,co,_,_,hout,p,c,L,K,dp,dc,dg,cg,pc,pg,cl,ck,hin,hs⟩
  obtain ⟨y,hy⟩ := card_pos.mp (show 0 < O.card by omega)
  have avoid {x : Fin 7} (h : x ∉ O) : x ≠ y := fun e => h (e ▸ hy)
  apply obstruction g hg p pg c pc cg y (hout _ hy) (avoid dp.2).symm (avoid dc.2).symm (avoid dg.2).symm
  constructor
  · rw [← cl]; apply card_le_card
    intro x hx; obtain ⟨ok,xp,xg,xc⟩ := hin x hx
    exact mem_filter.mpr ⟨mem_univ _,xg,xp,avoid ok.2,xc⟩
  · rw [← ck]; apply card_le_card
    intro x hx; obtain ⟨ok,xg,cx⟩ := hs x hx
    exact mem_filter.mpr ⟨mem_univ _,xg,fun eq => ((ht _ _).mp pc).2 (eq ▸ cx),avoid ok.2,cx⟩

private theorem from_example {d : Bool} {n m b : ℕ}
    (h : ∃ (R : Fin n → Fin n → Prop) (M : Finset (Fin n)),
      Tournament R ∧ M.card = b ∧ ∀ g ∈ M, ¬ At R 2 1 (if d then 0 else 1) (if d then 1 else 0) g)
    (claim : AtOrder d n m) : b < m := by
  by_contra! small
  obtain ⟨R,M,ht,cm,bad⟩ := h
  obtain ⟨g,hg,copy⟩ := claim _ R ht (Fintype.card_fin _) M (by omega)
  exact bad g hg copy

/-- The regular extremal blocks can be padded to any specified order. -/
private theorem permanent {d : Bool} {n m : ℕ} (order : 7 ≤ n) (claim : AtOrder d n m) :
    (if d then 3 else 4) ≤ m := by
  let r := if d then 0 else 1
  let s := if d then 1 else 0
  let b := 2*r+1+(2*s-1)
  have bn : b ≤ n := by cases d <;> simp [b,r,s] <;> omega
  have size : Fintype.card (Obstruction.Host r s (n-b)) = n := by
    simp [Obstruction.Host]; dsimp [b] at *; omega
  have hard := Obstruction.marked_card r s (n-b)
  have eq : marks r s = (if d then 3 else 4) := by cases d <;> rfl
  rw [eq] at hard
  by_contra! small
  obtain ⟨g,hg,copy⟩ := claim _ _ (Obstruction.edges_law r s (n-b)) size
    (Obstruction.marked r s (n-b)) (by omega)
  exact Obstruction.marked_fails 2 1 r s (n-b) g hg copy

/-- Exact minimum number of arbitrary marks for the incoming version,
at each host order at least seven. -/
theorem inward_frontier (n m : ℕ) (hn : 7 ≤ n) :
    AtOrder false n m ↔ (if n = 7 then 6 else 4) ≤ m := by
  constructor
  · intro claim
    by_cases e : n = 7
    · subst n; have h := from_example (d := false) Examples.seven_inward claim
      simpa using h
    · simpa [e] using permanent hn claim
  · intro bound V _ R ht size M hm
    by_cases e : n = 7
    · rw [if_pos e] at bound; exact SevenIn.upper R ht M (by omega) (by omega)
    · rw [if_neg e] at bound; exact EightIn.upper R ht M (by omega) (by omega)

/-- Exact minimum number of arbitrary marks for the outgoing version. -/
theorem outward_frontier (n m : ℕ) (hn : 7 ≤ n) :
    AtOrder true n m ↔ (if n = 7 then 5 else if n = 8 then 4 else 3) ≤ m := by
  constructor
  · intro claim
    by_cases e : n = 7
    · subst n; have h := from_example (d := true) seven_outward_lower claim
      simpa using h
    by_cases e' : n = 8
    · subst n; have h := from_example (d := true) Examples.eight_outward claim
      simpa using h
    · simpa [e,e'] using permanent hn claim
  · intro bound V _ R ht size M hm
    by_cases e : n = 7
    · rw [if_pos e] at bound; exact SevenOut.upper R ht M (by omega) (by omega)
    by_cases e' : n = 8
    · rw [if_neg e,if_pos e'] at bound; exact EightOut.upper R ht M (by omega) (by omega)
    · rw [if_neg e,if_neg e'] at bound; exact NineOut.upper R ht M (by omega) (by omega)

end SumnerLocal.MixedBrooms.Attachment.Cover

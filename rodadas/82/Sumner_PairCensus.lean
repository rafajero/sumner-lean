import Sumner_PairCandidates
import Mathlib.Data.Nat.Bitwise

namespace SumnerLocal.ThreeArmBounds.Pivot.LeafHall.Exchange.PairCensus
open Finset Forced17 MixedBrooms.Attachment.Graft
open DirectionExamples (D)
set_option maxRecDepth 24000
set_option maxHeartbeats 6000000

/-- The four outgoing leaves of the two end parents must use this common pool. -/
noncomputable def pool (b : Bool) (f : Fin 9 → Fin 32) :=
  univ.filter (fun v => (∀ i, f i≠v) ∧ (host b (f 0) v ∨ host b (f 8) v))

def candidatePair (i j : Fin 9) : Prop := (i=1 ∧ j=2) ∨ (i=2 ∧ j=3) ∨ (i=5 ∧ j=6)
instance (i j) : Decidable (candidatePair i j) := by unfold candidatePair; infer_instance

private def maskRow (b : Bool) (u : Fin 32) :=
  (if b then ThreeMove.hostRows else SevenSite.hostRows).get! u.val

private theorem maskRow_spec (b : Bool) (u v : Fin 32) :
    host b u v ↔ (maskRow b u).testBit v.val=true := by cases b <;> rfl

/-- Bits of the two parents' outgoing neighbours that are left free by the pair. -/
private def mask (b : Bool) (i j : Fin 9) (x y : Fin 32) :=
  (maskRow b (layout i j x y 0) ||| maskRow b (layout i j x y 8)) &&&
  ((4294966784 ||| 2^i.val ||| 2^j.val) &&& (4294967295 ^^^ (2^x.val ||| 2^y.val)))

private def masks : List ℕ :=
  [512,514,515,1024,1025,1026,1027,1536,1537,1538,2048,2049,2051,2560,2561,2562,3072,3073,3074,3584]

private noncomputable def bits (m : ℕ) := univ.filter (fun v : Fin 32 => m.testBit v.val=true)

private theorem masks_small (m : ℕ) (hm : m∈masks) : (bits m).card≤3 := by
  have table : masks.all (fun k => decide ((bits k).card≤3))=true := by decide
  exact of_decide_eq_true ((List.all_eq_true.mp table) _ hm)

private def Good (b : Bool) (i j : Fin 9) (x y : Fin 32) :=
  x≠y → (D i j → host b x y) → (D j i → host b y x) → mask b i j x y ∈ masks
private instance (b i j x y) : Decidable (Good b i j x y) := by unfold Good; infer_instance

private def checkSites (b : Bool) (i j : Fin 9) :=
  (sites b i j).all (fun x => (sites b j i).all (fun y => decide (Good b i j x y)))

private theorem finite_pools (b : Bool) (i j : Fin 9) (ord : i<j) (types : b=true ∨ ¬candidatePair i j) :
    ∀ x∈sites b i j, ∀ y∈sites b j i, Good b i j x y := by
  have table : ∀ t : Bool, ∀ a c : Fin 9, a<c → (t=true ∨ ¬candidatePair a c) → checkSites t a c=true := by
    intro t; cases t <;> decide
  have ok := table b i j ord types
  unfold checkSites at ok
  intro x hx y hy
  exact of_decide_eq_true ((List.all_eq_true.mp ((List.all_eq_true.mp ok) x hx)) y hy)

private theorem covers_pool (b : Bool) (g : Fin 9 ↪ Fin 32) (i j : Fin 9)
    (pin : ∀ k, k≠i → k≠j → g k=start k) : pool b g ⊆ bits (mask b i j (g i) (g j)) := by
  intro v hv
  obtain ⟨_,free,out⟩ := mem_filter.mp hv
  have same (k : Fin 9) : layout i j (g i) (g j) k=g k := by
    by_cases a : k=i
    · subst k; simp [layout]
    · by_cases c : k=j
      · subst k; simp [layout,a]
      · simp [layout,a,c,pin]
  have outbit : ((maskRow b (g 0)).testBit v.val || (maskRow b (g 8)).testBit v.val)=true := by
    rcases out with h|h
    · simp [(maskRow_spec b _ _).mp h]
    · simp [(maskRow_spec b _ _).mp h]
  have choices : 9≤v.val ∨ i.val=v.val ∨ j.val=v.val := by
    by_contra! no
    let k : Fin 9 := ⟨v.val,no.1⟩
    have fixed := pin k (fun h => no.2.1 (congrArg Fin.val h.symm)) (fun h => no.2.2 (congrArg Fin.val h.symm))
    exact free k (fixed.trans (Fin.ext rfl))
  have hi : ∀ w : Fin 32, (4294966784 : ℕ).testBit w.val=true ↔ 9≤w.val := by decide
  have allbits : ∀ w : Fin 32, (4294967295 : ℕ).testBit w.val=true := by decide
  have avail : ((4294966784 ||| 2^i.val ||| 2^j.val):ℕ).testBit v.val=true := by
    rcases choices with h|h|h
    · simp [Nat.testBit_or,(hi v).mpr h]
    · simp [Nat.testBit_or,Nat.testBit_two_pow,h]
    · simp [Nat.testBit_or,Nat.testBit_two_pow,h]
  have xi : (g i).val≠v.val := fun h => free i (Fin.ext h)
  have yj : (g j).val≠v.val := fun h => free j (Fin.ext h)
  apply mem_filter.mpr
  exact ⟨mem_univ _,by simp only [mask,Nat.testBit_and,Nat.testBit_or,same,outbit,Bool.true_and,avail,
    Nat.testBit_xor,allbits,Nat.testBit_two_pow_of_ne xi,Nat.testBit_two_pow_of_ne yj] at *; simp_all⟩

theorem pool_bound (b : Bool) (g : Fin 9 ↪ Fin 32) :
    rank (board (host b) parent sign g)≤(pool b g).card+4 := by
  classical
  have c := cover_bound (board (host b) parent sign g) (univ \ SevenSite.four) (pool b g) (by
    intro l other v hv
    have inside : l∈SevenSite.four := by by_contra h; exact other (mem_sdiff.mpr ⟨mem_univ _,h⟩)
    have profile := (by decide : ∀ l∈SevenSite.four, sign l=true ∧ (parent l=0 ∨ parent l=8)) l inside
    obtain ⟨free,arc⟩ := (mem_candidates _ _ _ _ _).mp hv
    refine mem_filter.mpr ⟨mem_univ _,(mem_free _ _).mp free,?_⟩
    rcases profile with ⟨sg,e|e⟩
    · left; simpa [orient,sg,e] using arc
    · right; simpa [orient,sg,e] using arc)
  exact c.trans_eq (by rw [show (univ \ SevenSite.four).card=4 by decide])

theorem pair_obstruction (b : Bool) (g : Fin 9 ↪ Fin 32) (leg : TerminalPair.Legal D (host b) g)
    {i j : Fin 9} (order : i<j) (types : b=true ∨ ¬candidatePair i j)
    (pin : ∀ k, k≠i → k≠j → g k=start k) : rank (board (host b) parent sign g)≤7 := by
  have ready (a e : Fin 9) (p : ∀ k, k≠a → k≠e → g k=start k) : Ready b a e (g a) := by
    intro k ka ke
    rw [← p k ka ke]
    exact ⟨fun h => ka (g.injective h),leg a k,leg k a⟩
  have ne := ne_of_lt order
  have possible := finite_pools b i j order types (g i) (cover_sites b i j _ ne (ready i j pin))
    (g j) (cover_sites b j i _ ne.symm (ready j i (fun k a e => pin k e a)))
    (fun h => ne (g.injective h)) (leg i j) (leg j i)
  have small := (card_le_card (covers_pool b g i j pin)).trans (masks_small _ possible)
  exact (pool_bound b g).trans (by omega)

end SumnerLocal.ThreeArmBounds.Pivot.LeafHall.Exchange.PairCensus

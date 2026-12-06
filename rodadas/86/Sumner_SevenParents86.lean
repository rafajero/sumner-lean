import Sumner_PairExample86

namespace SumnerLocal.ThreeArmBounds.Pivot.Round86.SevenParents
open Finset MixedBrooms SinkExtension Attachment.Graft
open Round85.LastLeaf Round85.LastLeaf.Example LeafHall.Exchange
set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

/-- Bit rows of the 32-vertex tournament. Sites 9 through 15 form the order-seven
Paley tournament. The remaining 25 sites form a cyclic tournament. -/
def hostRows : List ℕ := [1048574, 8388584, 4194282, 16777184, 2097134, 67108736, 33554336, 134217472, 268434944, 11264, 22528, 45056, 25088, 50176, 100864, 202240, 536755712, 1073511936, 2147024384, 4293983744, 4292935169, 4290838033, 4286643733, 4278255127, 4261477919, 4227923551, 4160814719, 4026597119, 3758161919, 3221356543, 2147745791, 524287]
def R (a b : Fin 32) : Prop := (hostRows.get! a.val).testBit b.val=true
instance : DecidableRel R := fun _ _ => inferInstanceAs (Decidable (_=true))
def high (v : Fin 32) := 9≤v.val ∧ v.val≤15
instance (v : Fin 32) : Decidable (high v) := inferInstanceAs (Decidable (_ ∧ _))

theorem host_profile : Tournament R ∧ (univ.filter (R 9)).card=3 ∧
    (univ.filter (R 9)).card≠17-1 ∧ (univ.filter (R 9)).card≠17-2 := by
  change (∀ a b, R a b ↔ a≠b ∧ ¬R b a) ∧ _
  decide

theorem robust : Robust R := Forced17.cut_of_route R (by decide)

theorem high_sites : (univ.filter high).card=7 ∧
    ∀ v : Fin 32, (high v ↔ 18≤(opposite R true v).card) ∧
      (high v ↔ 19≤(opposite R true v).card) := by
  simp only [opposite_true]; decide

private def copyRows : List (List (Fin 32)) := [
  [23, 22, 20, 25, 9, 3, 29, 8, 15, 1, 12, 17, 16, 27, 10, 4],
  [26, 8, 28, 29, 9, 7, 5, 25, 15, 14, 12, 16, 17, 4, 10, 19],
  [26, 21, 2, 7, 22, 3, 28, 1, 14, 11, 9, 16, 23, 17, 15, 19],
  [30, 19, 7, 16, 11, 23, 21, 28, 9, 10, 5, 27, 4, 17, 13, 25],
  [5, 6, 26, 2, 17, 3, 0, 4, 11, 15, 13, 30, 23, 31, 12, 1],
  [1, 0, 24, 27, 11, 9, 17, 25, 13, 15, 10, 2, 8, 7, 14, 20],
  [7, 2, 22, 29, 12, 24, 20, 28, 10, 11, 26, 4, 6, 5, 14, 21],
  [22, 5, 30, 15, 9, 28, 23, 25, 10, 14, 11, 16, 26, 6, 12, 19],
  [22, 21, 3, 17, 10, 6, 4, 9, 13, 15, 29, 1, 30, 23, 14, 25],
  [23, 5, 29, 6, 13, 11, 22, 4, 12, 9, 1, 20, 25, 18, 14, 21],
  [31, 27, 20, 26, 9, 7, 2, 16, 11, 15, 13, 19, 18, 0, 12, 30],
  [1, 2, 4, 6, 10, 5, 26, 12, 13, 18, 15, 25, 0, 20, 14, 27],
  [24, 16, 31, 1, 15, 21, 20, 28, 11, 10, 13, 22, 29, 4, 12, 7],
  [6, 2, 22, 11, 15, 31, 23, 26, 13, 14, 21, 30, 5, 8, 10, 29],
  [17, 30, 18, 26, 14, 8, 6, 16, 12, 13, 19, 1, 2, 31, 9, 23]]
def code (i : Fin 15) (j : Fin 16) : Fin 32 := (copyRows.get! i.val).get! j.val
private theorem injective : ∀ i, Function.Injective (code i) := by decide
def copy (i : Fin 15) : Fin 16 ↪ Fin 32 := ⟨code i,injective i⟩

private def freeRows : List ℕ := [3576457445, 3388221519, 3943970161, 2773799247, 998066048, 4109176952, 3398411019, 2838897055, 2635930021, 3708519821, 870466938, 4058712968, 1317946221, 455021211, 997231801]
private def vacant (i : Fin 15) (x : Fin 32) := (freeRows.get! i.val).testBit x.val=true
private instance (i x) : Decidable (vacant i x) := inferInstanceAs (Decidable (_=true))
private theorem free_code : ∀ i x, vacant i x ↔ ∀ j, code i j≠x := by decide
private theorem covers : ∀ a b : Fin 32, a≠b → ∃ i, vacant i a ∧ vacant i b := by decide

/-- All the certified copies are legal and have no correct free site for leaf 15. -/
theorem blocked (i : Fin 15) :
    Rooted pruned R 8 (copy i 8) (copy i) ∧ high (copy i 8) ∧ ¬Fits R true 8 (copy i) := by
  have legal : ∀ t j k, pruned j k → R (code t j) (code t k) := by decide
  have raw : ∀ t, high (code t 8) ∧ ∀ x, vacant t x → ¬R (code t 8) x := by decide
  refine ⟨⟨rfl,legal i⟩,(raw i).1,?_⟩
  rintro ⟨x,free,arc⟩
  exact (raw i).2 x ((free_code i x).mpr ((LeafHall.mem_free (copy i) x).mp free)) arc

private def leafCode (i : Fin 15) : Fin 16 := ([10, 10, 9, 9, 9, 9, 9, 9, 9, 9, 9, 10, 10, 9, 9] : List (Fin 16)).get i
private def destinations : List (List (Fin 32)) := [[0, 2, 11], [0, 1, 2], [0, 4, 5], [0, 1, 2], [7, 8, 9], [3, 5, 6], [8, 9, 13], [0, 2, 4], [0, 2, 11], [0, 2, 10], [1, 3, 4], [3, 7, 8], [0, 2, 3], [7, 9, 12], [10, 11, 20]]
private def spare (i : Fin 15) (j : Fin 3) : Fin 32 := (destinations.get! i.val).get! j.val

private theorem spare_outside (i : Fin 15) (a b : Fin 32) :
    ∃ j, spare i j≠a ∧ spare i j≠b := by
  classical
  have inj : ∀ t, Function.Injective (spare t) := by decide
  let e : Fin 3 ↪ Fin 32 := ⟨spare i,inj i⟩
  by_contra! no
  have s : univ.map e⊆({a,b} : Finset (Fin 32)) := by
    intro x mem
    obtain ⟨j,_,rfl⟩ := mem_map.mp mem
    by_cases eq : spare i j=a
    · exact mem_insert.mpr (Or.inl eq)
    · exact mem_insert.mpr (Or.inr (mem_singleton.mpr (no j eq)))
  have h := card_le_card s
  have upper := card_insert_le a ({b} : Finset (Fin 32))
  simp only [card_map,card_univ,Fintype.card_fin,card_singleton] at h upper
  omega

/-- Every reserved pair admits a blocked copy at one of the seven high-degree
sites. Keeping both reservations, one pendant relocation in that very copy
frees the final leaf position and preserves the other fifteen pruned vertices. -/
theorem every_pair (a b : Fin 32) (ne : a≠b) :
    ∃ (f : Fin 16 ↪ Fin 32) (l : Fin 16) (x : Fin 32), Rooted pruned R 8 (f 8) f ∧
      a∈LeafHall.free f ∧ b∈LeafHall.free f ∧ high (f 8) ∧ ¬Fits R true 8 f ∧
      (l=9 ∨ l=10) ∧ x∈LeafHall.free f ∧ x≠a ∧ x≠b ∧
      ∃ e : Fin 16 ⊕ Fin 1 ↪ Fin 32, (∀ u v, LeafTransfer.Add pruned 8 true 1 u v → R (e u) (e v)) ∧
        e (.inr 0)=f l ∧ e (.inl l)=x ∧ (∀ j, j≠l → e (.inl j)=f j) ∧
        (∀ j, e j≠a ∧ e j≠b) := by
  obtain ⟨i,ha,hb⟩ := covers a b ne
  obtain ⟨j,xa,xb⟩ := spare_outside i a b
  have facts : ∀ t, (leafCode t=9 ∨ leafCode t=10) ∧ R (code t 8) (code t (leafCode t)) ∧
      ∀ s, vacant t (spare t s) ∧ R (code t 0) (spare t s) := by decide
  have leaf : Pendant pruned 0 (leafCode i) true := by
    rcases (facts i).1 with h|h <;> rw [h] <;> unfold Pendant <;> decide
  have lp : leafCode i≠8 := by
    rcases (facts i).1 with h|h <;> rw [h] <;> decide
  have free {z : Fin 32} (hz : vacant i z) : z∈LeafHall.free (copy i) :=
    (LeafHall.mem_free (copy i) z).mpr ((free_code i z).mp hz)
  have xx := free ((facts i).2.2 j).1
  obtain ⟨e,ok,last,moved,kept⟩ := finish_by_relocation (b:=true) (blocked i).1 leaf lp xx
    ((facts i).2.2 j).2 (facts i).2.1
  refine ⟨copy i,leafCode i,spare i j,(blocked i).1,free ha,free hb,(blocked i).2.1,
    (blocked i).2.2,(facts i).1,xx,xa,xb,e,ok,last,moved,kept,?_⟩
  rintro (k|k)
  · by_cases eq : k=leafCode i
    · rw [eq,moved]; exact ⟨xa,xb⟩
    · rw [kept k eq]; exact ⟨(free_code i a).mp ha k,(free_code i b).mp hb k⟩
  · have eq : k=0 := Subsingleton.elim _ _
    rw [eq,last]; exact ⟨(free_code i a).mp ha _,(free_code i b).mp hb _⟩

/-- Exactly seven high sites are attainable, including when using the raised cutoff. -/
theorem eligible_seven : (eligible pruned R 8 true 19).card=7 := by
  classical
  have att : ∀ v : Fin 32, high v → ∃ i, code i 8=v := by decide
  have eq : eligible pruned R 8 true 19=univ.filter high := by
    ext v
    constructor
    · intro hv; exact mem_filter.mpr ⟨mem_univ _,((high_sites.2 v).2).mpr (mem_filter.mp hv).2⟩
    · intro hv
      have h := (mem_filter.mp hv).2
      obtain ⟨i,iv⟩ := att v h
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,⟨copy i,iv ▸ (blocked i).1⟩⟩,((high_sites.2 v).2).mp h⟩
  rw [eq]; exact high_sites.1

/-- The original seventeen-vertex tree embeds by its known universal bound. -/
theorem original_embeds : Embeds Forced17.Tree R := Family83.original26 R host_profile.1 (by decide)

end SumnerLocal.ThreeArmBounds.Pivot.Round86.SevenParents

import Sumner_FlexibleHall
import Sumner_Pool17

namespace SumnerLocal.ThreeArmBounds.Pivot.LeafHall.Exchange.Forced17.OldSite
open Finset FixedSlot MixedBrooms.Attachment.Turn.Labels MixedBrooms.Attachment.Graft
set_option maxRecDepth 32000
set_option maxHeartbeats 32000000

/-- Index 0,1,2 means site 9,10,11. The eight other core images stay put. -/
def dst (z : Fin 3) : Fin 32 := ⟨9+z.val,by omega⟩
def coreAt (z : Fin 3) (i : Fin 9) := if i=0 then dst z else start i
def pin (z : Fin 3) : Fin 17 := if z.val<2 then 11 else 9
noncomputable def E : Finset (Fin 32) := univ.filter (fun v => 12≤v.val)
noncomputable def near (z : Fin 3) : Finset (Fin 32) := ({9,10,11} : Finset (Fin 32)).erase (dst z)

/-- All oriented tree arcs are required. External sites outside W cannot be used. -/
def Repair (z : Fin 3) (W : Finset (Fin 32)) :=
  ∃ h : Fin 17 ↪ Fin 32, (∀ i, h (coreLabel i)=coreAt z i) ∧ FitsTwin h ∧
    h (pin z)=0 ∧ ∀ i, 12≤(h i).val → h i∈W

/-- The two outgoing leaves of parent 8 fill exactly the two remaining
near sites. This holds before prescribing any particular leaf at 0. -/
theorem forced_pair (z : Fin 3) (h : Fin 17 ↪ Fin 32)
    (core : ∀ i, h (coreLabel i)=coreAt z i) (ok : FitsTwin h) :
    ({14,15} : Finset (Fin 17)).map h = near z := by
  apply saturated_image
  · intro i hi
    have arc := (by decide : ∀ k ∈ ({14,15} : Finset (Fin 17)), Tree (coreLabel 8) k) i hi
    have sees : Twin 8 (h i) := by simpa only [core,show coreAt z 8=8 from rfl] using ok _ _ arc
    have n4 : h i ≠ 4 := fun eq => (by decide : ∀ k ∈ ({14,15} : Finset (Fin 17)), k≠coreLabel 4) i hi
      (h.injective (eq.trans (core 4).symm))
    have nz : h i ≠ dst z := fun eq => (by decide : ∀ k ∈ ({14,15} : Finset (Fin 17)), k≠coreLabel 0) i hi
      (h.injective (eq.trans (core 0).symm))
    exact (by decide : ∀ w v, Twin 8 v → v≠4 → v≠dst w → v∈near w) z (h i) sees n4 nz
  · exact (by decide : ∀ w, ({14,15} : Finset (Fin 17)).card=(near w).card) z

/-- A canonical order for the twelve internal images. Entries are tree labels. -/
def inside (z : Fin 3) (a : Fin 12) : Fin 17 :=
  (([[11,1,2,3,4,5,6,7,8,0,14,15],
     [11,1,2,3,4,5,6,7,8,14,0,15],
     [9,1,2,3,4,5,6,7,8,14,15,0]] : List (List (Fin 17))).get! z.val).get! a.val

def outerLeaf (z : Fin 3) (j : Fin 5) : Fin 8 :=
  ((if z.val<2 then [0,1,3,4,7] else [1,2,3,4,7]) : List (Fin 8)).get! j.val

def outside (z : Fin 3) (j : Fin 5) : Fin 17 := ⟨9+(outerLeaf z j).val,by omega⟩

private def low : Fin 12 ↪ Fin 32 := ⟨fun a => ⟨a.val,by omega⟩,by decide⟩
private def coreIndex (z : Fin 3) (i : Fin 9) : Fin 12 := ⟨(coreAt z i).val,
  (by decide : ∀ w k, (coreAt w k).val<12) z i⟩
private def readLabel (z : Fin 3) : Fin 12 ⊕ Fin 5 → Fin 17 := Sum.elim (inside z) (outside z)
private noncomputable def labels (z : Fin 3) : Fin 12 ⊕ Fin 5 ≃ Fin 17 :=
  Equiv.ofBijective (readLabel z) ((by decide : ∀ w, Function.Bijective (readLabel w)) z)

def accepts (z : Fin 3) (j : Fin 5) (v : Fin 32) : Prop :=
  if j.val=0 then v.val≤25+z.val else if j.val=1 then
    (if z.val<2 then v.val≤25+z.val else 25+z.val<v.val) else True
instance (z j v) : Decidable (accepts z j v) := by unfold accepts; infer_instance

noncomputable def rows (z : Fin 3) (W : Finset (Fin 32)) (j : Fin 5) := W.filter (accepts z j)

/-- After the compulsory pair and the prescribed leaf at 0, the five
external rows are an exact model of full 17-vertex embeddings. -/
theorem repair_iff_rows (z : Fin 3) (W : Finset (Fin 32)) (extW : W ⊆ E) :
    Repair z W ↔ Fits (rows z W) := by
  constructor
  · rintro ⟨h,core,ok,pinned,allowed⟩
    let insideMap : Fin 12 ↪ Fin 17 := ⟨inside z,(by decide : ∀ w, Function.Injective (inside w)) z⟩
    let S := univ.map insideMap
    let T := univ.filter (fun v : Fin 32 => v.val<12)
    have block := forced_pair z h core ok
    have insideSmall (a) : (h (inside z a)).val<12 := by
      rcases (by decide : ∀ w i, (∃ k, inside w i=coreLabel k) ∨ inside w i=pin w ∨
        inside w i ∈ ({14,15} : Finset (Fin 17))) z a with ⟨k,eq⟩|eq|pair
      · rw [eq,core]; exact (coreIndex z k).isLt
      · rw [eq,pinned]; decide
      · have mem : h (inside z a)∈near z := block ▸ mem_map.mpr ⟨_,pair,rfl⟩
        exact (by decide : ∀ w v, v∈near w → v.val<12) z _ mem
    have occupied : S.map h=T := by
      apply saturated_image
      · intro i hi
        obtain ⟨a,_,rfl⟩ := mem_map.mp hi
        exact mem_filter.mpr ⟨mem_univ _,insideSmall a⟩
      · change (univ.map insideMap).card=T.card
        rw [card_map,card_univ]
        decide
    have ext (j) : 12≤(h (outside z j)).val := by
      by_contra! small
      have member : h (outside z j)∈S.map h := occupied.symm ▸ mem_filter.mpr ⟨mem_univ _,small⟩
      obtain ⟨i,hi,eq⟩ := mem_map.mp member
      obtain ⟨a,_,rfl⟩ := mem_map.mp hi
      exact (by decide : ∀ w a j, inside w a≠outside w j) z a j (h.injective eq)
    refine ⟨⟨fun j => h (outside z j),h.injective.comp ((by decide : ∀ w, Function.Injective (outside w)) z)⟩,?_⟩
    intro j
    apply mem_filter.mpr
    refine ⟨allowed _ (ext j),?_⟩
    let l := outerLeaf z j
    have model := leaf_model.1 (parent l) l
    have seen : orient Twin (sign l) (coreAt z (parent l)) (h (outside z j)) := by
      cases d : sign l with
      | true => simpa only [orient,if_true,core] using (ok _ _ (model.1.mpr ⟨rfl,d⟩))
      | false => simpa only [orient,Bool.false_eq_true,if_false,core] using (ok _ _ (model.2.mpr ⟨rfl,d⟩))
    exact (by unfold orient; decide : ∀ w j v, 12≤v.val →
      orient Twin (sign (outerLeaf w j)) (coreAt w (parent (outerLeaf w j))) v → accepts w j v) z j _ (ext j) seen
  · rintro ⟨f,valid⟩
    have good (j) := mem_filter.mp (valid j)
    have ext (j) : 12≤(f j).val := (mem_filter.mp (extW (good j).1)).2
    have apart (a : Fin 12) (j : Fin 5) : low a ≠ f j := by
      intro eq
      have same : a.val=(f j).val := congrArg Fin.val eq
      have := ext j
      omega
    let both := combine low f apart
    let h := (labels z).symm.toEmbedding.trans both
    have atIn (a) : h (inside z a)=low a := by
      change both ((labels z).symm ((labels z) (.inl a)))=_
      rw [Equiv.symm_apply_apply]
      rfl
    have atOut (j) : h (outside z j)=f j := by
      change both ((labels z).symm ((labels z) (.inr j)))=_
      rw [Equiv.symm_apply_apply]
      rfl
    have body (i) : h (coreLabel i)=coreAt z i := by
      rw [← (by decide : ∀ w k, inside w (coreIndex w k)=coreLabel k) z i,atIn]
      rfl
    refine ⟨h,body,?_,?_,?_⟩
    · intro i k arc
      obtain ⟨a,rfl⟩ := (labels z).surjective i
      obtain ⟨b,rfl⟩ := (labels z).surjective k
      cases a with
      | inl a =>
        cases b with
        | inl b =>
          change Twin (h (inside z a)) (h (inside z b))
          rw [atIn,atIn]
          exact (by decide : ∀ w a b, Tree (inside w a) (inside w b) → Twin (low a) (low b)) z a b arc
        | inr j =>
          change Twin (h (inside z a)) (h (outside z j))
          rw [atIn,atOut]
          exact (by decide : ∀ w a j v, Tree (inside w a) (outside w j) → 12≤v.val →
            accepts w j v → Twin (low a) v) z a j _ arc (ext j) (good j).2
      | inr j =>
        cases b with
        | inl b =>
          change Twin (h (outside z j)) (h (inside z b))
          rw [atIn,atOut]
          exact (by decide : ∀ w j b v, Tree (outside w j) (inside w b) → 12≤v.val →
            accepts w j v → Twin v (low b)) z j b _ arc (ext j) (good j).2
        | inr k => exact False.elim ((by decide : ∀ w j k, ¬Tree (outside w j) (outside w k)) z j k arc)
    · rw [← (by decide : ∀ w, inside w 0=pin w) z,atIn]; rfl
    · intro i large
      obtain ⟨a,rfl⟩ := (labels z).surjective i
      cases a with
      | inl a =>
        change 12≤(h (inside z a)).val at large
        rw [atIn] at large
        exact False.elim ((Nat.not_le_of_gt a.isLt) large)
      | inr j =>
        change h (outside z j)∈W
        rw [atOut]
        exact (good j).1

end SumnerLocal.ThreeArmBounds.Pivot.LeafHall.Exchange.Forced17.OldSite

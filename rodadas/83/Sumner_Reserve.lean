import Sumner_ThreeMoveHost

namespace SumnerLocal.ThreeArmBounds.Pivot.LeafHall.Exchange.Reserve83
open Finset Forced17 ThreeMove
set_option maxHeartbeats 18000000
set_option maxRecDepth 65000

abbrev Kept := {v : Fin 17 // v≠12 ∧ v≠13}
def p : Kept := ⟨2,by decide⟩
def q : Kept := ⟨6,by decide⟩
noncomputable def S : Finset (Fin 32) := {0,2,3,4}

def Covers (U : Finset (Fin 32)) : Prop := ∀ x y : Fin 32, x∉U → y∉U → x≠y →
  ∃ a∈U, ∃ b∈U, a≠b ∧ R a x ∧ R b y

theorem covers : Covers S := by unfold Covers; decide

theorem extend {U : Finset (Fin 32)} (f : Kept ↪ Fin 32)
    (off : ∀ i, f i∉U) (body : ∀ i j : Kept, Forced17.Tree i.val j.val → R (f i) (f j))
    (a b : Fin 32) (ha : a∈U) (hb : b∈U) (ne : a≠b)
    (ea : R a (f p)) (eb : R b (f q)) :
    ∃ g : Fin 17 ↪ Fin 32, (∀ i : Kept, g i.val=f i) ∧ g 12=a ∧ g 13=b ∧
      ∀ i j, Forced17.Tree i j → R (g i) (g j) := by
  let g (i : Fin 17) := if h : i=12 then a else if h' : i=13 then b else f ⟨i,h,h'⟩
  have ga : g 12=a := by simp [g]
  have gb : g 13=b := by simp [g]
  have same (i : Kept) : g i.val=f i := by simp [g,i.property.1,i.property.2]
  have parts (i : Fin 17) : i=12 ∨ i=13 ∨ ∃ j : Kept, j.val=i := by
    by_cases h : i=12
    · exact Or.inl h
    by_cases k : i=13
    · exact Or.inr (Or.inl k)
    exact Or.inr (Or.inr ⟨⟨i,h,k⟩,rfl⟩)
  have inj : Function.Injective g := by
    intro i j h
    rcases parts i with rfl|rfl|⟨u,rfl⟩ <;> rcases parts j with rfl|rfl|⟨v,rfl⟩
    · rfl
    · exact (ne (ga.symm.trans (h.trans gb))).elim
    · exact (off v ((ga.symm.trans (h.trans (same v))) ▸ ha)).elim
    · exact (ne ((gb.symm.trans (h.trans ga)).symm)).elim
    · rfl
    · exact (off v ((gb.symm.trans (h.trans (same v))) ▸ hb)).elim
    · exact (off u ((ga.symm.trans (h.symm.trans (same u))) ▸ ha)).elim
    · exact (off u ((gb.symm.trans (h.symm.trans (same u))) ▸ hb)).elim
    · exact congrArg Subtype.val (f.injective ((same u).symm.trans (h.trans (same v))))
  refine ⟨⟨g,inj⟩,same,ga,gb,?_⟩
  intro i j edge
  change R (g i) (g j)
  rcases parts i with rfl|rfl|⟨u,rfl⟩
  · have jj := (by decide : ∀ v, Forced17.Tree 12 v → v=(2:Fin 17)) j edge
    subst j; exact ga.symm ▸ (same p).symm ▸ ea
  · have jj := (by decide : ∀ v, Forced17.Tree 13 v → v=(6:Fin 17)) j edge
    subst j; exact gb.symm ▸ (same q).symm ▸ eb
  · have jh := (by decide : ∀ x y, Forced17.Tree x y → y≠12 ∧ y≠13) u.val j edge
    let v : Kept := ⟨j,jh⟩
    exact (same u).symm ▸ (same v).symm ▸ body u v edge

/-- The core and every surviving leaf keep the particular images of the input copy. -/
theorem every_pruned_copy (f : Kept ↪ Fin 32) (off : ∀ i, f i∉S)
    (body : ∀ i j : Kept, Forced17.Tree i.val j.val → R (f i) (f j)) :
    ∃ g : Fin 17 ↪ Fin 32, (∀ i : Kept, g i.val=f i) ∧ g 12∈S ∧ g 13∈S ∧
      ∀ i j, Forced17.Tree i j → R (g i) (g j) := by
  have diff : f p≠f q := fun e => (by decide : p≠q) (f.injective e)
  obtain ⟨a,ha,b,hb,ne,ea,eb⟩ := covers _ _ (off p) (off q) diff
  obtain ⟨g,same,x,y,arcs⟩ := extend f off body a b ha hb ne ea eb
  exact ⟨g,same,x.symm ▸ ha,y.symm ▸ hb,arcs⟩

end SumnerLocal.ThreeArmBounds.Pivot.LeafHall.Exchange.Reserve83

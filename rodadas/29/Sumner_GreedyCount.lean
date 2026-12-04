import Sumner_GreedyPositions

namespace SumnerLocal.ThreeArmBounds.Greedy
open Finset

noncomputable def band (a b : ℕ) := (range b).filter (a ≤ ·)
@[simp] theorem in_band {a b j : ℕ} : j ∈ band a b ↔ a ≤ j ∧ j < b := by simp [band,and_comm]

noncomputable def tally (P : ℕ → Prop) (a b : ℕ) : ℕ := by
  classical exact ((band a b).filter P).card

theorem tally_as (P : ℕ → Prop) {a b : ℕ} (S : Finset ℕ)
    (mem : ∀ j, j ∈ S ↔ j ∈ band a b ∧ P j) : tally P a b = S.card := by
  classical
  unfold tally; congr 1; ext j; rw [mem_filter,mem]

theorem tally_le (P Q : ℕ → Prop) {a b : ℕ}
    (imp : ∀ j, j ∈ band a b → P j → Q j) : tally P a b ≤ tally Q a b := by
  classical
  unfold tally
  apply card_le_card
  intro j h
  obtain ⟨inside,ok⟩ := mem_filter.mp h
  exact mem_filter.mpr ⟨inside,imp j inside ok⟩

theorem cut (P : ℕ → Prop) {a b c : ℕ} (ab : a ≤ b) (bc : b ≤ c) :
    tally P a c = tally P a b + tally P b c := by
  classical
  unfold tally
  rw [← card_union_of_disjoint]
  · congr 1; ext j; by_cases pj : P j <;> simp [pj]; omega
  · apply disjoint_left.mpr
    intro j h k
    have x := (in_band.mp (mem_filter.mp h).1).2
    have y := (in_band.mp (mem_filter.mp k).1).1
    omega

def Feedback (E : ℕ → ℕ → Prop) (h : ℕ) : Prop :=
  ∀ l t, l < t → t ≤ h → tally (fun v => ¬ E l v) (l+1) t ≤ tally (E l) (l+1) t

variable {X : Type} [Fintype X] {p : X → X} {r : X}
variable {E : ℕ → ℕ → Prop} {rule : X → (X → ℕ) → Prop} {h : ℕ}

def Leaf (p : X → X) (r x : X) := ¬ ∃ y, Child p r x y

/-- Recover one leaf for each missing position of every unfinished prefix. -/
theorem prefix_bound (L : Layout p r E rule h) (feedback : Feedback E h) (t : ℕ)
    (th : t ≤ h) (unfinished : ∃ y, t ≤ L.time y) :
    tally (fun j => ¬ ∃ x, L.time x = j) 0 t ≤
      tally (fun j => ∃ x, L.time x = j ∧ Leaf p r x) 0 t := by
  classical
  let f := L.time
  let miss (j : ℕ) := ¬ ∃ x, f x = j
  let leaf (j : ℕ) := ∃ x, f x=j ∧ Leaf p r x
  change tally miss 0 t ≤ tally leaf 0 t
  induction t using Nat.strong_induction_on with
  | h t ih =>
    by_cases zero : t=0
    · subst t; simp [tally,band]
    have rootF : f r = 0 := L.root
    have big : (univ.filter (fun y => t ≤ f y)).Nonempty := by
      obtain ⟨y,hy⟩ := unfinished; exact ⟨y,mem_filter.mpr ⟨mem_univ _,hy⟩⟩
    obtain ⟨y,ym,minY⟩ := exists_min_image _ f big
    have yT := (mem_filter.mp ym).2
    have yr : y≠r := by rintro rfl; rw [rootF] at yT; omega
    have early : f (p y)<t := by
      by_contra no
      have m := minY (p y) (mem_filter.mpr ⟨mem_univ _,by omega⟩)
      have ord : f (p y)<f y := L.earlier y yr
      omega
    let active (v : X) := f v<t ∧ ∃ w, Child p r v w ∧ t≤f w
    have anyActive : (univ.filter active).Nonempty :=
      ⟨p y,mem_filter.mpr ⟨mem_univ _,early,y,⟨yr,rfl⟩,yT⟩⟩
    obtain ⟨x,xm,lastX⟩ := exists_max_image _ f anyActive
    obtain ⟨xt,w,cw,wt⟩ := (mem_filter.mp xm).2
    let left := f x+1
    let I := band left t
    let O := I.filter (E (f x))
    let H := I.filter (fun j => ∃ v, f v=j)
    let B := I.filter leaf
    have subO : O ⊆ H := by
      intro j hj
      obtain ⟨mem,edge⟩ := mem_filter.mp hj
      obtain ⟨a,b⟩ := in_band.mp mem
      obtain ⟨z,hz,_⟩ := L.sat x w cw (xt.trans_le th) j a (b.trans_le wt) edge
      exact mem_filter.mpr ⟨mem,z,hz⟩
    have subB : B ⊆ H := by
      intro j hj; obtain ⟨inside,v,hv,_⟩ := mem_filter.mp hj
      exact mem_filter.mpr ⟨inside,v,hv⟩
    have descendants (j : {j // j ∈ H \ B}) :
        ∃ v z, f v = j.val ∧ Child p r v z ∧ f z ∈ H \ O := by
      obtain ⟨inH,notB⟩ := mem_sdiff.mp j.property
      obtain ⟨ji,v,hv⟩ := mem_filter.mp inH
      obtain ⟨lo,high⟩ := in_band.mp ji
      have internal : ¬ Leaf p r v := fun endV => notB (mem_filter.mpr ⟨ji,v,hv,endV⟩)
      obtain ⟨z,cz⟩ := Classical.byContradiction (fun absent => internal absent) 
      have vz : f v < f z := cz.2 ▸ L.earlier z cz.1
      have zt : f z < t := by
        by_contra no
        have activeV : active v := ⟨hv ▸ high,z,cz,by omega⟩
        have bound := lastX v (mem_filter.mpr ⟨mem_univ _,activeV⟩)
        change f x+1 ≤ j.val at lo; omega
      have zi : f z ∈ I := in_band.mpr ⟨by omega,zt⟩
      refine ⟨v,z,hv,cz,mem_sdiff.mpr ⟨mem_filter.mpr ⟨zi,z,rfl⟩,?_⟩⟩
      intro out
      have outgoing := (mem_filter.mp out).2
      obtain ⟨b,eq,old⟩ := L.sat x w cw (xt.trans_le th) (f z) (by change f x < f z; change f x+1 ≤ j.val at lo; omega) (zt.trans_le wt) outgoing
      have same : b=z := f.injective eq
      change f (p b) ≤ f x at old
      rw [same,cz.2,hv] at old
      change f x+1 ≤ j.val at lo; omega
    choose v z hv child used using descendants
    let g (j : {j // j ∈ H \ B}) : {j // j ∈ H \ O} := ⟨f (z j),used j⟩
    have inj : Function.Injective g := by
      intro a b eq
      have zv := f.injective (congrArg Subtype.val eq)
      have same : v a = v b := (child a).2.symm.trans ((congrArg p zv).trans (child b).2)
      exact Subtype.ext ((hv a).symm.trans ((congrArg f same).trans (hv b)))
    have bound : (H \ B).card ≤ (H \ O).card := by
      simpa only [Fintype.card_coe] using Fintype.card_le_of_injective g inj
    rw [card_sdiff subB,card_sdiff subO] at bound
    have ob := card_le_card subO
    have bb := card_le_card subB
    have ratio : tally (E (f x)) left t ≤ tally leaf left t := by
      rw [tally_as _ O (fun _ => mem_filter),tally_as _ B (fun _ => mem_filter)]
      omega
    have nohit : tally miss left t ≤ tally (fun j => ¬ E (f x) j) left t := by
      apply tally_le
      intro j inside m ed
      exact m (mem_filter.mp (subO (mem_filter.mpr ⟨inside,ed⟩))).2
    have tail := nohit.trans ((feedback (f x) t xt th).trans ratio)
    have oldPart := ih (f x) xt (xt.le.trans th) ⟨w,xt.le.trans wt⟩
    have singleton : band (f x) left = {f x} := by
      ext j; simp only [in_band,mem_singleton]; dsimp [left]; omega
    have usedX : ¬ miss (f x) := fun m => m ⟨x,rfl⟩
    have zeroMiss : tally miss (f x) left=0 := by
      rw [tally_as _ ∅]; rfl
      intro j
      rw [singleton,mem_singleton,iff_false_left (not_mem_empty _)]
      rintro ⟨rfl,m⟩; exact usedX m
    rw [cut miss (a:=0) (b:=left) (by omega) (by dsimp [left]; omega),
      cut leaf (a:=0) (b:=left) (by omega) (by dsimp [left]; omega),
      cut miss (a:=0) (b:=f x) (Nat.zero_le _) (by dsimp [left]; omega),
      cut leaf (a:=0) (b:=f x) (Nat.zero_le _) (by dsimp [left]; omega),zeroMiss]
    omega

/-- At order n+k−1 the schedule is entirely inside the real host. -/
theorem fits (L : Layout p r E rule h) (feedback : Feedback E h)
    (space : Fintype.card X + (by classical exact (univ.filter (Leaf p r)).card) ≤ h+1) :
    ∀ x, L.time x < h := by
  classical
  by_contra no
  push_neg at no
  obtain ⟨u,hu⟩ := no
  let f := L.time
  obtain ⟨v,_,maxV⟩ := exists_max_image (univ : Finset X) f ⟨u,mem_univ _⟩
  have hv : h ≤ f v := hu.trans (maxV u (mem_univ _))
  have endV : Leaf p r v := by
    rintro ⟨y,yr,par⟩
    have lt : f (p y)<f y := L.earlier y yr
    rw [par] at lt
    exact (Nat.not_lt_of_ge (maxV y (mem_univ _))) lt
  let allPos := univ.map f
  let leafPos := (univ.filter (Leaf p r)).map f
  have vm : f v ∈ allPos := mem_map.mpr ⟨v,mem_univ _,rfl⟩
  have vl : f v ∈ leafPos := mem_map.mpr ⟨v,mem_filter.mpr ⟨mem_univ _,endV⟩,rfl⟩
  have count := prefix_bound L feedback h le_rfl ⟨v,hv⟩
  have mh : tally (fun j => ¬ ∃ x, f x=j) 0 h = (range h \ allPos).card := by
    unfold tally; congr 1; ext j; simp [band,allPos]
  have lh : tally (fun j => ∃ x, f x=j ∧ Leaf p r x) 0 h ≤ (leafPos.erase (f v)).card := by
    let S := (band 0 h).filter (fun j => ∃ x, f x=j ∧ Leaf p r x)
    rw [tally_as _ S (fun _ => mem_filter)]
    apply card_le_card
    intro j hj
    obtain ⟨hI,x,eq,tip⟩ := mem_filter.mp hj
    have jl := (in_band.mp hI).2
    exact mem_erase.mpr ⟨by omega,mem_map.mpr ⟨x,mem_filter.mpr ⟨mem_univ _,tip⟩,eq⟩⟩
  have used : range h ∩ allPos ⊆ allPos.erase (f v) := by
    intro j hj; obtain ⟨lt,present⟩ := mem_inter.mp hj
    have := mem_range.mp lt; exact mem_erase.mpr ⟨by omega,present⟩
  have usedBound := card_le_card used
  rw [card_erase_of_mem vm] at usedBound
  rw [card_erase_of_mem vl] at lh
  have ac : allPos.card = Fintype.card X := by simp [allPos]
  have lc : leafPos.card = (univ.filter (Leaf p r)).card := by simp [leafPos]
  have pos := card_pos.mpr ⟨f v,vm⟩
  have pos' := card_pos.mpr ⟨f v,vl⟩
  have parts := card_sdiff_add_card_inter (range h) allPos
  rw [card_range] at parts
  change tally (fun j => ¬ ∃ x, f x=j) 0 h ≤ tally (fun j => ∃ x, f x=j ∧ Leaf p r x) 0 h at count
  rw [mh] at count
  omega

end SumnerLocal.ThreeArmBounds.Greedy

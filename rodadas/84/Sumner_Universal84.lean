import Sumner_FamilyPivots84

namespace SumnerLocal.ThreeArmBounds.Pivot.Round84
open MixedBrooms SinkExtension

private def schedule (r s : ℕ) : Fin 3 → Rule (whole r s) :=
  ([pivot0 r s, pivot1 r s, pivot3 r s] : List (Rule (whole r s))).get

/-- Three pivots cover a degree window. The first two inequalities ensure the
overlaps, and the last one ensures a tournament has a vertex in the window. -/
theorem window_bound (r s M : ℕ)
    (zeroOne : max (max (2*s+17) (s+20)) (14+r+s) + (2*r+5) ≤ M)
    (oneThree : max (2*s+16) (s+18) + max (2*s+12) (s+12) ≤ M)
    (room : 2*(2*r+11)+3 ≤ M) : Universal (whole r s) M := by
  apply by_window (schedule r s) M (2*r+11) 2 (by omega)
  intro z lo hi
  by_cases left : z.val < 2*r+5
  · refine ⟨0,?_⟩
    change 2 ≤ z.val ∧ z.val + max (max (2*s+17) (s+20)) (14+r+s) < M
    omega
  by_cases mid : z.val < max (2*s+12) (s+12)
  · refine ⟨1,?_⟩
    change 2*r+5 ≤ z.val ∧ z.val + max (2*s+16) (s+18) < M
    omega
  · refine ⟨2,?_⟩
    change max (2*s+12) (s+12) ≤ z.val ∧ z.val + (2*r+11) < M
    omega

theorem diagonal_tail (t : ℕ) (h : 2 ≤ t) : Universal (whole t t) (4*t+28) := by
  intro V _ R ht n; exact window_bound t t (4*t+28) (by omega) (by omega) (by omega) R ht n

/-- Index of a vertex in the original labelling of round 83. -/
private def raw (t : ℕ) : Nodes t t → ℕ
  | .inl i => ([0,1,2,3,4,5,6,7,8,9,10,12,13,16] : List ℕ).get i
  | .inr (.inl i) => if i.val=0 then 11 else 17+2*(i.val-1)
  | .inr (.inr j) => if j.val<2 then 14+j.val else 18+2*(j.val-2)

private def oldCode (t : ℕ) : Fin 17 → Nodes t t :=
  ([.inl 0,.inl 1,.inl 2,.inl 3,.inl 4,.inl 5,.inl 6,.inl 7,.inl 8,
    .inl 9,.inl 10,.inr (.inl 0),.inl 11,.inl 12,.inr (.inr 0),
    .inr (.inr ⟨1,by omega⟩),.inl 13] : List (Nodes t t)).get

private theorem old_raw (t : ℕ) (i : Fin 17) : raw t (oldCode t i)=i.val := by
  fin_cases i <;> rfl

private def code (t : ℕ) (i : Fin (17+2*t)) : Nodes t t :=
  if h : i.val<17 then oldCode t ⟨i.val,h⟩
  else if (i.val-17)%2=0 then .inr (.inl ⟨(i.val-17)/2+1,by have := i.isLt; omega⟩)
  else .inr (.inr ⟨(i.val-17)/2+2,by have := i.isLt; omega⟩)

private theorem code_raw (t : ℕ) (i : Fin (17+2*t)) : raw t (code t i)=i.val := by
  unfold code
  split
  · exact old_raw t _
  · split
    · change (if (i.val-17)/2+1=0 then 11 else 17+2*((i.val-17)/2+1-1))=i.val
      rw [if_neg (by omega)]; omega
    · change (if (i.val-17)/2+2<2 then 14+((i.val-17)/2+2) else 18+2*((i.val-17)/2+2-2))=i.val
      rw [if_neg (by omega)]; omega

private theorem old_edges (t : ℕ) (x y : Fin 17) (h : (x.val,y.val) ∈ Family83.base) :
    whole t t (oldCode t x) (oldCode t y) := by
  have ok : edge Round83Pivots.g0 x y :=
    (by decide : ∀ i j : Fin 17, (i.val,j.val) ∈ Family83.base → edge Round83Pivots.g0 i j) x y h
  simp only [edge,Round83Pivots.g0,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at ok
  rcases ok with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|
    ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|
    ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  all_goals first | rfl | change edge fixed _ _; decide

private theorem extra_edges {t x y : ℕ} (h : (x,y) ∈ Family83.extra t) :
    (∃ k<t, x=17+2*k ∧ y=0) ∨ (∃ k<t, x=8 ∧ y=18+2*k) := by
  induction t with
  | zero => exact (List.not_mem_nil _ h).elim
  | succ t ih =>
    simp only [Family83.extra,List.mem_cons,Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|old
    · exact Or.inl ⟨t,by omega,rfl,rfl⟩
    · exact Or.inr ⟨t,by omega,rfl,rfl⟩
    · rcases ih old with ⟨k,hk,a,b⟩|⟨k,hk,a,b⟩
      · exact Or.inl ⟨k,by omega,a,b⟩
      · exact Or.inr ⟨k,by omega,a,b⟩

private theorem labelled_edges (t : ℕ) (x y : Fin (17+2*t)) (h : Family83.tree t x y) :
    whole t t (code t x) (code t y) := by
  change (x.val,y.val) ∈ Family83.base ++ Family83.extra t at h
  rcases List.mem_append.mp h with base|more
  · have bounds : ∀ e ∈ Family83.base, e.1<17 ∧ e.2<17 := by
      intro e he
      simp only [Family83.base,List.mem_cons,List.not_mem_nil,or_false] at he
      rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    obtain ⟨hx,hy⟩ := bounds _ base
    simp only [code,dif_pos hx,dif_pos hy]
    exact old_edges t _ _ base
  · rcases extra_edges more with ⟨k,_,hx,hy⟩|⟨k,_,hx,hy⟩
    · have ax : ¬x.val<17 := by omega
      have ay : y.val<17 := by omega
      have even : (x.val-17)%2=0 := by omega
      simp only [code,dif_neg ax,dif_pos ay,if_pos even]
      have eq : (⟨y.val,ay⟩ : Fin 17)=0 := Fin.ext hy
      rw [eq]; rfl
    · have ax : x.val<17 := by omega
      have ay : ¬y.val<17 := by omega
      have odd : ¬(y.val-17)%2=0 := by omega
      simp only [code,dif_pos ax,dif_neg ay,if_neg odd]
      have eq : (⟨x.val,ax⟩ : Fin 17)=8 := Fin.ext hx
      rw [eq]; rfl

theorem labelled_all (t : ℕ) : Universal (Family83.tree t) (4*t+28) := by
  intro V _ R ht n
  by_cases big : 2 ≤ t
  · obtain ⟨f,h⟩ := diagonal_tail t big R ht n
    let e : Fin (17+2*t) ↪ Nodes t t := ⟨code t,by
      intro i j eq; exact Fin.ext ((code_raw t i).symm.trans ((congrArg (raw t) eq).trans (code_raw t j)))⟩
    exact ⟨e.trans f,fun i j a => h _ _ (labelled_edges t i j a)⟩
  · have cases : t=0 ∨ t=1 := by omega
    rcases cases with rfl|rfl
    · obtain ⟨f,h⟩ := Family83.original26 R ht (by omega)
      exact ⟨f,fun i j a => h i j ((by decide : ∀ i j, Family83.tree 0 i j → LeafHall.Exchange.Forced17.Tree i j) i j a)⟩
    · exact labelledOne32 R ht (by omega)

theorem sumner_family (t : ℕ) : Universal (Family83.tree t) (2*(17+2*t)-2) := by
  intro V _ R ht n; exact labelled_all t R ht (by omega)

/-- Removing private leaves preserves all the remaining labelled edges. -/
theorem restrict_counts {r s t M : ℕ} (hr : r≤t) (hs : s≤t)
    (large : Universal (whole t t) M) : Universal (whole r s) M := by
  intro V _ R ht n
  obtain ⟨f,ok⟩ := large R ht n
  let i : Fin (r+1) ↪ Fin (t+1) := ⟨Fin.castLE (by omega), fun _ _ h => Fin.ext (congrArg (fun a : Fin (t+1) => a.val) h)⟩
  let j : Fin (s+2) ↪ Fin (t+2) := ⟨Fin.castLE (by omega), fun _ _ h => Fin.ext (congrArg (fun a : Fin (t+2) => a.val) h)⟩
  let e := Function.Embedding.sumMap (Function.Embedding.refl (Fin 14)) (Function.Embedding.sumMap i j)
  refine ⟨e.trans f,?_⟩
  rintro (x|x|x) (y|y|y) h <;> exact ok _ _ h

/-- The four-vertex margin covers two unmatched leaves on either side. -/
theorem two_unmatched (r s : ℕ) (left : r≤s+2) (right : s≤r+2) :
    Universal (whole r s) (2*(17+r+s)-2) := by
  intro V _ R ht n
  by_cases large : 2≤max r s
  · apply restrict_counts (t:=max r s) (le_max_left ..) (le_max_right ..)
      (by exact @diagonal_tail (max r s) large) R ht
    omega
  · exact window_bound r s _ (by omega) (by omega) (by omega) R ht n

/-- If the variable right arm fits together with the incoming leaves, pivot 0
alone proves a bound one vertex below Sumner's. -/
theorem at_zero (r s B : ℕ) (arm : Universal (right0 s) B) (fits : B≤14+r+s) :
    Universal (whole r s) (2*(17+r+s)-3) := by
  intro V _ R ht n
  exact single (pivot0Budget r s B (by exact @arm)) R ht (by
    change (2*max B (14+r+s)-1)+(2*2-1)+1 ≤ _; omega)

/-- Arbitrarily many additional incoming leaves are allowed, with at most two
more outgoing leaves than incoming leaves. -/
theorem incoming_side (r s : ℕ) (h : s≤r+2) : Universal (whole r s) (2*(17+r+s)-2) := by
  intro V _ R ht n
  by_cases near : r≤s+2
  · exact two_unmatched r s near h R ht n
  by_cases three : r=s+3
  · exact window_bound r s _ (by omega) (by omega) (by omega) R ht n
  by_cases small : s≤1
  · have cases : s=0 ∨ s=1 := by omega
    rcases cases with rfl|rfl
    · exact at_zero r 0 18 (by exact @smallRight0) (by omega) R ht (by omega)
    · exact at_zero r 1 18 (by exact @smallRight1) (by omega) R ht (by omega)
  · exact at_zero r s _ (by exact @right0_bound s) (by omega) R ht (by omega)

end SumnerLocal.ThreeArmBounds.Pivot.Round84

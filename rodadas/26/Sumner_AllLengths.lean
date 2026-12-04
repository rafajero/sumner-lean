import Sumner_LiftWindow

namespace SumnerLocal.MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed.SecondSite.Interior.Long
open Median Finset
variable {V : Type}

private theorem best_suffix (R : V → V → Prop) (A B : List V) (best : Best R (A++B)) : Best R B := by
  induction A with
  | nil => exact best
  | cons a A ih =>
    apply ih
    intro K perm
    have h := best _ (perm.cons a)
    have eq := (perm.map (back R a)).sum_eq
    change row R a (A++B) + cost R (A++B) ≤ row R a K + cost R K at h
    unfold row at h; omega

private theorem order_leaves (d : ℕ) (R : V → V → Prop) (ht : Tournament R)
    (e : Fin (d+6) ↪ V) (w : Fin (d+6) ↪ Fin (d+6))
    (tip : w (rootAt d) = Fin.last (d+5)) (sk : Walk d R (w.trans e)) :
    ∃ f : Fin (d+6) ↪ Fin (d+6), f (family d).tip = Fin.last (d+5) ∧
      Fits (family d) R (f.trans e) ∧ R (e (f 1)) (e (f 0)) := by
  by_cases yp : R (e (w 1)) (e (w 0))
  · exact ⟨w,tip,fits_iff.mpr sk,yp⟩
  · let sw := Equiv.swap (0 : Fin (d+6)) 1
    have fixed (i : Fin (d+6)) (hi : 2 ≤ i.val) : sw i = i := by
      apply Equiv.swap_apply_of_ne_of_ne
      · intro eq; have h := congrArg Fin.val eq; change i.val=0 at h; omega
      · intro eq; have h := congrArg Fin.val eq; change i.val=1 at h; omega
    let f := sw.toEmbedding.trans w
    have fix (i : Fin (d+6)) (hi : 2 ≤ i.val) : f i = w i := congrArg w (fixed i hi)
    have fv : f 0 = w 1 := by
      change w (Equiv.swap (0 : Fin (d+6)) 1 0) = w 1; rw [Equiv.swap_apply_left]
    have fy : f 1 = w 0 := by
      change w (Equiv.swap (0 : Fin (d+6)) 1 1) = w 0; rw [Equiv.swap_apply_right]
    have rt := fix (rootAt d) (by change 2 ≤ d+4; omega)
    refine ⟨f,rt.trans tip,fits_iff.mpr ?_,?_⟩
    · obtain ⟨pg,yg,steps,xb⟩ := sk
      change Walk d R (fun i => e (f i))
      have g := fix 2 (by change 2 ≤ 2; decide)
      refine ⟨by simpa only [fv,g] using yg,by simpa only [fy,g] using pg,?_,?_⟩
      · intro i; change R (e (f (fromAt i))) (e (f (toAt i)))
        rw [fix (fromAt i) (by change 2 ≤ i.val+2; omega),fix (toAt i) (by change 2 ≤ i.val+3; omega)]
        exact steps i
      · change R (e (f (leafAt d))) (e (f (forkAt d)))
        rw [fix (leafAt d) (by change 2 ≤ d+5; omega),fix (forkAt d) (by change 2 ≤ d+3; omega)]
        exact xb
    · rw [fy,fv]
      exact (ht _ _).mpr ⟨fun h => (show (0 : Fin (d+6)) ≠ 1 from fun eq => Nat.zero_ne_one (congrArg Fin.val eq)) (w.injective (e.injective h)),yp⟩

/-- Three initial vertices, a nonempty interval of arbitrary length, and six terminal vertices. -/
theorem anchor_long (m : ℕ) : Anchored (family (m+4)) := by
  intro V R ht e path best
  let pos : Fin 10 ↪ Fin (m+10) := ⟨firstPos m 3,by
    intro i j eq; have h := congrArg Fin.val eq
    change (if i.val≤3 then i.val else i.val+m) = (if j.val≤3 then j.val else j.val+m) at h
    apply Fin.ext; split_ifs at h <;> omega⟩
  let l := pos.trans e
  let z := e (lastPos m 3 3)
  have left : Best R ([0,1,2,3].map l) := by
    let rest := List.ofFn (fun i : Fin (m+6) => e ⟨i.val+4,by omega⟩)
    have split : List.ofFn e = ([0,1,2,3].map l) ++ rest := by
      rw [List.ofFn_succ,List.ofFn_succ,List.ofFn_succ,List.ofFn_succ]; rfl
    exact best_prefix _ _ (split ▸ best)
  have right : Best R ([4,5,6,7,8,9].map l) := by
    have split := List.ofFn_add (m:=m+4) (n:=6) (fun i => e i)
    have b := best_suffix R _ _ (split ▸ best)
    have eq : (List.ofFn fun j : Fin 6 => e (Fin.natAdd (m+4) j)) = [4,5,6,7,8,9].map l := by
      simp [List.ofFn_succ,l,pos,firstPos,Fin.natAdd,Nat.add_comm,Nat.add_left_comm,Nat.add_assoc]
      decide
    exact eq ▸ b
  obtain ⟨w,c,hc,hit,tip,links⟩ := ten_slots R ht l z
    (along R e path _ _ rfl) (along R e path _ _ rfl) (along R e path _ _ rfl)
    (along R e path _ _ (by change 4+m=3+m+1; omega))
    (along R e path _ _ (by change 5+m=4+m+1; omega))
    (along R e path _ _ (by change 6+m=5+m+1; omega))
    (along R e path _ _ (by change 7+m=6+m+1; omega))
    (along R e path _ _ (by change 8+m=7+m+1; omega))
    (along R e path _ _ (by change 9+m=8+m+1; omega)) left right
  obtain ⟨last,walk⟩ := lift_walk R e path w c hc hit tip links
  exact order_leaves (m+4) R ht e (stretch m c w hit) last walk

private theorem anchor_seven : Anchored (family 1) := by
  intro V R ht e path best
  have ord : List.ofFn e = ([0,1,2,3,4,5,6] : List (Fin 7)).map e := rfl
  obtain ⟨w,tip,pg,yg,gu,ub,bt,xb⟩ := Median.last_seven R ht e path (ord ▸ best)
  apply order_leaves 1 R ht e w tip
  refine ⟨pg,yg,?_,xb⟩
  intro i
  have cases3 : ∀ j : Fin 3, j=0 ∨ j=1 ∨ j=2 := by decide
  rcases cases3 i with h|h|h <;> rw [h] <;> assumption

/-- There may be any number s of subdivisions before the second branch. -/
theorem anchor (s : ℕ) : Anchored (family (s+1)) := by
  cases s with
  | zero => exact anchor_seven
  | succ s =>
    cases s with
    | zero => exact anchorEight
    | succ s =>
      cases s with
      | zero => exact anchorNine
      | succ m => exact anchor_long m

end SumnerLocal.MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed.SecondSite.Interior.Long

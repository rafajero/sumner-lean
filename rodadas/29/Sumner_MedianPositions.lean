import Sumner_GreedyCount
import Batteries.Tactic.OpenPrivate

namespace SumnerLocal.MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed.SecondSite.Median
open private append_cost from Sumner_MedianWindow
open private best_suffix from Sumner_AllLengths

theorem rotate_head {V : Type} (R : V → V → Prop) (v : V) (L : List V)
    (best : Best R (v::L)) : (L.map (back R v)).sum ≤ (L.map (fun x => back R x v)).sum := by
  have h := best (L++[v]) (by simp)
  rw [cost_cons,append_cost] at h
  simp [row] at h
  omega

theorem best_middle {V : Type} (R : V → V → Prop) (A B C : List V)
    (h : Best R (A++B++C)) : Best R B :=
  best_suffix R A B (best_prefix (A++B) C h)

end SumnerLocal.MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed.SecondSite.Median

namespace SumnerLocal.ThreeArmBounds.Greedy
open Finset
open MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed.SecondSite
open Median MixedBrooms

private theorem one_slot (P : ℕ → Prop) (a : ℕ) [DecidablePred P] :
    tally P a (a+1) = if P a then 1 else 0 := by
  classical
  by_cases h : P a
  · rw [if_pos h,tally_as _ {a}]
    · simp
    · intro j; simp only [mem_singleton,in_band]
      constructor
      · rintro rfl; exact ⟨⟨le_rfl,Nat.lt_succ_self _⟩,h⟩
      · rintro ⟨⟨_,_⟩,_⟩; omega
  · rw [if_neg h,tally_as _ ∅]
    · rfl
    · intro j; simp only [not_mem_empty,false_iff,in_band]
      rintro ⟨⟨l,u⟩,pj⟩
      have eq : j=a := by omega
      exact h (eq ▸ pj)

private theorem tally_sum (P : ℕ → Prop) [DecidablePred P] (a n : ℕ) :
    tally P a (a+n) = ((List.range' a n).map (fun j => if P j then 1 else 0)).sum := by
  induction n generalizing a with
  | zero =>
    have eq : band a a = ∅ := by ext j; simp
    simp [tally,eq,show List.range' a 0 = [] from rfl]
  | succ n ih =>
    rw [cut P (a:=a) (b:=a+1) (by omega) (by omega),one_slot]
    rw [show List.range' a (n+1) = a::List.range' (a+1) n from rfl,List.map_cons,List.sum_cons]
    have h := ih (a+1)
    rw [show a+(n+1) = a+1+n by omega,h]

private theorem split_range (a b c : ℕ) (ab : a≤b) (bc : b≤c) :
    List.range' a (b-a) ++ List.range' b (c-b) = List.range' a (c-a) := by
  have h := List.range'_append a (b-a) (c-b) 1
  simpa only [Nat.one_mul,show a+(b-a)=b by omega,show c-b+(b-a)=c-a by omega] using h

/-- A median ordering of an arbitrary finite host, extended by an infinite
transitive tail. Only positions below the host size are needed in the result. -/
theorem ordered_host {V : Type} [Fintype V] [Nonempty V] (R : V → V → Prop) (ht : Tournament R) :
    ∃ (v : ℕ → V) (E : ℕ → ℕ → Prop), Tournament E ∧
      (∀ i lo, ∃ j, lo ≤ j ∧ E i j) ∧ Feedback E (Fintype.card V) ∧
      (∀ i j, i < Fintype.card V → j < Fintype.card V → v i = v j → i=j) ∧
      ∀ i j, i < Fintype.card V → j < Fintype.card V → E i j → R (v i) (v j) := by
  classical
  let n := Fintype.card V
  obtain ⟨K,len,nd,_,best⟩ := Interior.median_marks R univ n (by simp [n])
  let v (i : ℕ) := K.getD i (Classical.choice (inferInstance : Nonempty V))
  have pos (i : ℕ) (hi : i<n) : v i = K.get ⟨i,len.symm ▸ hi⟩ := List.getD_eq_get _ _ _
  have uniq (i j : ℕ) (hi : i<n) (hj : j<n) (eq : v i=v j) : i=j := by
    rw [pos _ hi,pos _ hj] at eq
    exact congrArg Fin.val (List.nodup_iff_injective_get.mp nd eq)
  let E (i j : ℕ) := if i<n ∧ j<n then R (v i) (v j) else i<j
  have real {i j} (a : i<n) (b : j<n) : E i j ↔ R (v i) (v j) := by simp [E,a,b]
  refine ⟨v,E,?_,?_,?_,uniq,fun i j hi hj h => (real hi hj).mp h⟩
  · intro i j
    by_cases hi : i<n <;> by_cases hj : j<n
    · simp only [E,hi,hj,and_self,if_true]
      rw [ht (v i) (v j)]
      exact and_congr_left (fun _ => not_congr ⟨uniq _ _ hi hj,congrArg v⟩)
    all_goals simp [E,hi,hj]; omega
  · intro i lo
    exact ⟨lo+i+n+1,by omega,by simp [E,show ¬ lo+i+n+1<n by omega]; omega⟩
  · intro l t lt th
    change t ≤ n at th
    have whole : (List.range' 0 n).map v = K := by
      rw [← List.range_eq_range']
      apply List.ext_get (by simp [len])
      intro j hj hK
      simp only [List.get_map,List.get_range]
      exact pos j (len ▸ hK)
    let A := List.range' 0 l
    let B := List.range' (l+1) (t-(l+1))
    let C := List.range' t (n-t)
    have split : A ++ (l::B) ++ C = List.range' 0 n := by
      have mid : l::B = List.range' l (t-l) := by
        rw [show t-l=(t-(l+1))+1 by omega]; rfl
      rw [mid]; change List.range' 0 l ++ List.range' l (t-l) ++ List.range' t (n-t) = _
      rw [show (List.range' 0 l ++ List.range' l (t-l)) = List.range' 0 t by
        simpa using split_range 0 l t (by omega) (by omega)]
      simpa using split_range 0 t n (by omega) th
    have sub : Best R (v l :: B.map v) := by
      apply best_middle R (A.map v) (v l :: B.map v) (C.map v)
      have ordered := congrArg (List.map v) split
      simp only [List.map_append,List.map_cons] at ordered
      rwa [ordered,whole]
    have lreal : l<n := lt.trans_le th
    have bounds {j : ℕ} (hj : j ∈ B) : l<j ∧ j<t := by
      obtain ⟨low,high⟩ := List.mem_range'_1.mp hj; omega
    have left : ((B.map v).map (back R (v l))) =
        B.map (fun j => if ¬ E l j then 1 else 0) := by
      rw [List.map_map]; apply List.map_congr
      intro j hj
      obtain ⟨above,below⟩ := bounds hj
      have ne : v j ≠ v l := fun eq => (Nat.ne_of_gt above) (uniq _ _ (below.trans_le th) lreal eq)
      simp [Function.comp,back,E,lreal,below.trans_le th,ht (v j) (v l),ne]
    have right : ((B.map v).map (fun y => back R y (v l))) =
        B.map (fun j => if E l j then 1 else 0) := by
      rw [List.map_map]; apply List.map_congr
      intro j hj
      have jreal := (bounds hj).2.trans_le th
      simp [Function.comp,back,E,lreal,jreal]
    have move := rotate_head R (v l) (B.map v) sub
    rw [left,right] at move
    have add : l+1+(t-(l+1))=t := by omega
    rw [← add, tally_sum, tally_sum]
    exact move
end SumnerLocal.ThreeArmBounds.Greedy

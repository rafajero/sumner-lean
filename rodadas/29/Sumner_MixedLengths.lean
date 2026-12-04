import Sumner_DownForest

namespace SumnerLocal.MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed.SecondSite.Paired
open Finset Graft Bridge.Blocks Interior
open private best_suffix from Sumner_AllLengths
variable {V : Type} [Fintype V]

/-- True adds the new vertex before the private fork, false after it. -/
noncomputable def longer (before : Bool) : Arm :=
  if before then .inward 1 0 else .inward 0 1

theorem longer_extra (before : Bool) : extra (longer before) = 1 := by cases before <;> rfl

private theorem short_at_degree (R : V → V → Prop) (ht : Tournament R) (t : V)
    (large : 12 ≤ (nb (rev R) t).card) (room : 16 ≤ Fintype.card V) (o : Bool) :
    Copy (model (shortArm o)) V R t := by
  classical
  let P := nb (rev R) t
  have many : 12 ≤ P.card := large
  have lift (p : V) (E : V → V → Prop) : P.filter (fun v => E p v) ⊆ nb E p :=
    fun v h => (mem_nb E p v).mpr (mem_filter.mp h).2
  cases o with
  | false =>
    obtain ⟨b,bP,hi,_⟩ := degrees_on R ht P 6 0 (by omega)
    exact Long.high 1 V R ht b t ((mem_nb (rev R) t b).mp bP)
      (hi.trans (card_le_card (lift b (rev R)))) room
  | true =>
    obtain ⟨b,bP,hi,ho⟩ := degrees_on R ht P 5 1 (by omega)
    have bt := (mem_nb (rev R) t b).mp bP
    obtain ⟨v,hv⟩ := card_pos.mp ho
    obtain ⟨vt,bv⟩ := mem_filter.mp hv
    have vt' := (mem_nb (rev R) t v).mp vt
    have two : 1 < (nb R b).card := one_lt_card.mpr
      ⟨v,(mem_nb R b v).mpr bv,t,(mem_nb R b t).mpr bt,((ht _ _).mp vt').1⟩
    exact OutLeaf.high R ht bt (hi.trans (card_le_card (lift b (rev R)))) two (by omega)

/-- Any marked vertex which sends a marked edge has ample outdegree if the
common high-predecessor construction is unavailable. -/
private theorem rich_before (R : V → V → Prop) (ht : Tournament R) (M : Finset V)
    (hn : 20 ≤ Fintype.card V)
    (none : ¬ ∃ b t, t ∈ M ∧ R b t ∧ 7 ≤ (nb (rev R) b).card ∧ 2 ≤ (nb R b).card)
    {p g : V} (pm : p ∈ M) (gm : g ∈ M) (pg : R p g) : 11 ≤ (nb R p).card := by
  classical
  have bal := RootDegrees.degree_total R ht p
  have two : 2 ≤ (nb R p).card := by
    by_contra few
    let P := nb (rev R) p
    have n : 18 ≤ P.card := by change 18 ≤ (nb (rev R) p).card; omega
    obtain ⟨b,bP,hi,ho⟩ := degrees_on R ht P 7 2 (by omega)
    have lift (E : V → V → Prop) : P.filter (fun v => E b v) ⊆ nb E b :=
      fun v h => (mem_nb E b v).mpr (mem_filter.mp h).2
    exact none ⟨b,p,pm,(mem_nb (rev R) p b).mp bP,hi.trans (card_le_card (lift (rev R))),
      ho.trans (card_le_card (lift R))⟩
  have small : ¬ 7 ≤ (nb (rev R) p).card := fun h => none ⟨p,g,gm,pg,h,two⟩
  omega

private theorem seven_at_end (R : V → V → Prop) (ht : Tournament R) (e : Fin 7 ↪ V)
    (best : Median.Best R (List.ofFn e)) :
    ∃ w : Fin 7 ↪ Fin 7, w 5 = 6 ∧ Skeleton R (w.trans e) ∧ R (e (w 1)) (e (w 0)) := by
  have nd := List.nodup_ofFn.mpr e.injective
  have chain := List.chain'_iff_get.mp (Median.chain ht _ nd best)
  have path (i : Fin 6) : R (e i.castSucc) (e i.succ) := by
    have p := chain i.val (by simp)
    simpa only [List.get_ofFn] using p
  obtain ⟨w,tip,sk,yp⟩ := Long.anchor 0 V R ht e path best
  obtain ⟨pg,yg,steps,xb⟩ := Long.fits_iff.mp sk
  exact ⟨w,tip,⟨pg,yg,steps 0,steps 1,steps 2,xb⟩,yp⟩

/-- The seven-position suffix and the two eight-position frames can all
use the same last marked vertex in their respective copies. -/
private theorem eight_at_end (R : V → V → Prop) (ht : Tournament R) (M : Finset V)
    (hm : 8 ≤ M.card)
    (rich : ∀ {p g}, p ∈ M → g ∈ M → R p g → 11 ≤ (nb R p).card) :
    ∃ t ∈ M, (∀ o, Copy (model (shortArm o)) V R t) ∧
      ∀ pre, Copy (model (longer pre)) V R t := by
  classical
  obtain ⟨K,len,nd,inside,best⟩ := median_marks R M 8 hm
  let e : Fin 8 ↪ V := ⟨fun i => K.get (Fin.cast len.symm i),by
    intro i j eq
    have h := List.nodup_iff_injective_get.mp nd eq
    exact Fin.ext (congrArg (fun i : Fin K.length => i.val) h)⟩
  have ord : List.ofFn e = K := by
    apply List.ext_get (by simp [len]); intro i hi hj
    rw [List.get_ofFn]; rfl
  have em (i : Fin 8) : e i ∈ M := inside _ (List.get_mem _ _ _)
  have best8 := ord.symm ▸ best
  have path (i : Fin 7) : R (e i.castSucc) (e i.succ) := by
    have chain := List.chain'_iff_get.mp (Median.chain ht _ (ord.symm ▸ nd) best8)
    simpa only [List.get_ofFn] using chain i.val (by simp)
  let pref : Fin 7 ↪ Fin 8 := ⟨Fin.castSucc,Fin.castSucc_injective _⟩
  let suff : Fin 7 ↪ Fin 8 := ⟨Fin.succ,Fin.succ_injective _⟩
  have atFront : Median.Best R (List.ofFn (pref.trans e)) :=
    Median.best_prefix (List.ofFn (pref.trans e)) [e 7] best8
  have atBack : Median.Best R (List.ofFn (suff.trans e)) :=
    best_suffix R [e 0] (List.ofFn (suff.trans e)) best8
  obtain ⟨w,tip,sk,yp⟩ := seven_at_end R ht (suff.trans e) atBack
  let q := w.trans (suff.trans e)
  have tip7 : q 5 = e 7 := congrArg (fun i => e (suff i)) tip
  have qm (i) : q i ∈ M := em _
  refine ⟨e 7,em 7,?_,?_⟩
  · intro o
    rw [← tip7]
    have p := rich (qm 0) (qm 2) sk.1
    have b := rich (qm 4) (qm 5) sk.2.2.2.2.1
    exact common_low R ht q sk yp (by omega) (by omega) o
  · intro pre
    cases pre with
    | true =>
      obtain ⟨v,vr,sk,yp⟩ := Long.anchor 1 V R ht e path best8
      have hi := rich (em (v 0)) (em (v 2)) (sk 0 2 (Long.family 2).first)
      obtain ⟨f,rt,ar,_⟩ := reserve_window (Long.family 2) R ht (v.trans e) [] sk yp (by simp) hi
      exact ⟨f,rt.trans (congrArg e vr),ar⟩
    | false =>
      obtain ⟨v,vr,sk,yp⟩ := seven_at_end R ht (pref.trans e) atFront
      let q' := v.trans (pref.trans e)
      have walk : Long.Walk 1 R q' := by
        obtain ⟨pg,yg,gu,ub,bt,xb⟩ := sk
        refine ⟨pg,yg,?_,xb⟩
        intro j
        have cases3 : ∀ i : Fin 3, i=0 ∨ i=1 ∨ i=2 := by decide
        rcases cases3 j with h|h|h <;> rw [h] <;> assumption
      have hi := rich (em (pref (v 0))) (em (pref (v 2))) sk.1
      have apart (i) : q' i ∉ [e 7] := by
        simp only [List.mem_singleton]
        intro eq
        have same := e.injective eq
        have := congrArg Fin.val same
        change (v i).val = 7 at this
        omega
      obtain ⟨f,rt,ar,free⟩ := reserve_window (Long.family 1) R ht q' [e 7] (Long.fits_iff.mpr walk)
        yp apart hi
      have fresh i : e 7 ≠ f i := fun eq => free i (by simp [eq])
      have link : R (f (Interior.branch (Long.family 1)).root) (e 7) := by
        rw [rt]; change R (e (pref (v 5))) (e 7)
        rw [vr]; exact path 6
      exact ⟨Tail.extendMap f (e 7) fresh,rfl,Tail.extendEdges f ar _ fresh link⟩

/-- Eight marks suffice for a shared tip of the specified twelve-vertex arm
and either orientation of the eleven-vertex arm. The copies are alternatives. -/
theorem mixed_joint (pre : Bool) : Guaranteed
    (fun U _ R z => Copy (model (longer pre)) U R z ∧ ∀ o, Copy (model (shortArm o)) U R z) 8 23 := by
  classical
  intro U _ R ht M hm hn
  have low (h : ∀ {p g}, p ∈ M → g ∈ M → R p g → 11 ≤ (nb R p).card) :=
    eight_at_end R ht M hm h
  cases pre with
  | false =>
    by_cases high : ∃ t ∈ M, 12 ≤ (nb (rev R) t).card
    · obtain ⟨t,tm,dt⟩ := high
      exact ⟨t,tm,Tail.high (short_guarantee false) R ht t (by omega) (by omega),
        short_at_degree R ht t dt (by omega)⟩
    obtain ⟨t,tm,a,b⟩ := low (fun {p _} pm _ _ => by
      have h : ¬ 12 ≤ (nb (rev R) p).card := fun v => high ⟨p,pm,v⟩
      have := RootDegrees.degree_total R ht p; omega)
    exact ⟨t,tm,b false,a⟩
  | true =>
    by_cases high : ∃ b t, t ∈ M ∧ R b t ∧ 7 ≤ (nb (rev R) b).card ∧ 2 ≤ (nb R b).card
    · obtain ⟨b,t,tm,bt,hi,ho⟩ := high
      exact ⟨t,tm,Long.high 2 U R ht b t bt hi (by omega),common_high R ht bt (by omega) ho (by omega)⟩
    obtain ⟨t,tm,a,b⟩ := low (rich_before R ht M (by omega) high)
    exact ⟨t,tm,b true,a⟩

theorem mixed_both (pre leaf d : Bool) (R : V → V → Prop) (ht : Tournament R) (M : Finset V)
    (marks : 16 ≤ M.card) (room : 46 ≤ Fintype.card V) :
    Both R (model (longer pre)) (model (shortArm leaf)) d M := by
  apply both_from_joint (k:=8) (n:=23) ?_ (by decide) R ht d M marks room
  intro U _ S law A m n
  obtain ⟨z,hm,a,b⟩ := mixed_joint pre U S law A m n
  exact ⟨z,hm,a,b leaf⟩

noncomputable def mixedPair (pre leaf d side : Bool) :=
  rootedAt (model (longer pre)) (model (shortArm leaf)) d side

theorem mixed_fixed (pre leaf d side : Bool) : Guaranteed (Copy (mixedPair pre leaf d side)) 16 46 := by
  intro U _ R ht M hm hn
  exact fixed_endpoint (mixed_both pre leaf d R ht M hm hn) side

theorem fixed_with_27 (pre leaf d side : Bool) : Guaranteed (Copy (mixedPair pre leaf d side)) 27 55 := by
  intro U _ R ht M hm hn
  exact mixed_fixed pre leaf d side U R ht M (by omega) (by omega)

theorem mixed_pair_order (pre leaf d side : Bool) : Fintype.card (mixedPair pre leaf d side).Nodes = 23 := by
  change Fintype.card (Bridge.joined (model (longer pre)) (model (shortArm leaf)) d).Nodes = _
  rw [Bridge.order,arm_order,arm_order,longer_extra,short_extra]

/-- The third short arm joins whichever endpoint was specified beforehand. -/
theorem thirtyfour_in_fiftyseven (pre leaf c i s o : Bool) (R : V → V → Prop) (ht : Tournament R)
    (room : 57 ≤ Fintype.card V) :
    ∃ z, Copy (three (model (longer pre)) (model (shortArm leaf)) (model (shortArm c)) i s o) V R z := by
  apply Bridge.forget_mark (M:=univ)
  apply Bridge.marked_bridge (short_guarantee c) (mixed_fixed pre leaf i s) R ht o
  · simp only [card_univ]; omega
  all_goals simp only [arm_order,short_extra,mixed_pair_order]; omega

end SumnerLocal.MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed.SecondSite.Paired

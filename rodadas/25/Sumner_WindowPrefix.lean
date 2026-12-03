import Sumner_WindowGrowth

namespace SumnerLocal.MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed.SecondSite.Interior
open Finset

def Anchored {k : ℕ} (W : Window k) : Prop :=
  ∀ (V : Type) (R : V → V → Prop), Tournament R → ∀ e : Fin (k+3) ↪ V,
    (∀ i : Fin (k+2), R (e i.castSucc) (e i.succ)) → Median.Best R (List.ofFn e) →
    ∃ f : Fin (k+3) ↪ Fin (k+3), f W.tip = Fin.last (k+2) ∧
      Fits W R (f.trans e) ∧ R (e (f 1)) (e (f 0))

/-- Keep the prescribed last position of a median prefix, then follow
the remaining vertices of the same median order. -/
theorem extend_prefix {k : ℕ} (W : Window k) (anchor : Anchored W) : Scaffold W := by
  classical
  intro V _ R ht M r room
  obtain ⟨K,len,nd,inside,best⟩ := median_marks R M _ room
  let P := K.take (k+3)
  let L := K.drop (k+3)
  have split : P++L = K := List.take_append_drop _ _
  have plen : P.length = k+3 := by simp [P,len]
  have tailen : L.length = r := by simp [L,len]
  rw [← split] at nd inside best
  have parts := List.nodup_append.mp nd
  let e : Fin (k+3) ↪ V := ⟨fun i => P.get (Fin.cast plen.symm i),by
    intro i j eq
    have same := List.nodup_iff_injective_get.mp parts.1 eq
    exact Fin.ext (congrArg (fun z : Fin P.length => z.val) same)⟩
  have ordered : List.ofFn e = P := by
    apply List.ext_get (by simp [plen])
    intro i hi hj
    rw [List.get_ofFn]; rfl
  have bestP := Median.best_prefix P L best
  have path := Median.chain ht P parts.1 bestP
  have consecutive (i : Fin (k+2)) : R (e i.castSucc) (e i.succ) :=
    (List.chain'_iff_get.mp path) i.val (by rw [plen]; omega)
  obtain ⟨f,tip,sk,yp⟩ := anchor V R ht e consecutive (ordered.symm ▸ bestP)
  have after : List.Chain R (e (Fin.last (k+2))) L := by
    have ch := Median.chain ht (P++L) nd best
    obtain ⟨_,tail,bridge⟩ := List.chain'_append.mp ch
    cases eq : L with
    | nil => exact List.Chain.nil
    | cons b bs =>
      rw [eq] at bridge tail
      apply List.Chain.cons _ tail
      apply bridge _ _ b (by simp)
      have nonempty : P ≠ [] := fun h => by simp [h] at plen
      rw [List.getLast?_eq_getLast P nonempty]
      change some _ = some _
      rw [List.getLast_eq_get]
      apply congrArg some; apply congrArg P.get; apply Fin.ext
      change P.length-1 = k+2; omega
  refine ⟨f.trans e,L,sk,yp,tailen,parts.2.1,?_,?_,?_⟩
  · intro i
    have h : e (f i) ∈ P := List.get_mem _ _ _
    exact ⟨inside _ (List.mem_append_left _ h),fun z => parts.2.2 h z⟩
  · exact fun x hx => inside x (List.mem_append_right _ hx)
  · change List.Chain R (e (f W.tip)) L; rwa [tip]

end SumnerLocal.MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed.SecondSite.Interior

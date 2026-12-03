import Sumner_TwoSiteFamily

namespace SumnerLocal.MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed.SecondSite.Median
open Finset
variable {V : Type}

/-- Forward-pair penalty: one exactly when the later vertex points back. -/
noncomputable def back (R : V → V → Prop) (x y : V) : ℕ := by
  classical exact if R y x then 1 else 0

noncomputable def row (R : V → V → Prop) (x : V) (L : List V) := (L.map (back R x)).sum

noncomputable def cost (R : V → V → Prop) (L : List V) : ℕ :=
  List.recOn L 0 (fun x xs subtotal => row R x xs + subtotal)

@[simp] theorem cost_nil (R : V → V → Prop) : cost R [] = 0 := rfl

@[simp] theorem cost_cons (R : V → V → Prop) (x : V) (xs : List V) :
    cost R (x::xs) = row R x xs + cost R xs := rfl

def Best (R : V → V → Prop) (L : List V) := ∀ K, K.Perm L → cost R L ≤ cost R K

theorem best_exists (R : V → V → Prop) (M : List V) : ∃ L, L.Perm M ∧ Best R L := by
  classical
  let P (n : ℕ) := ∃ L, L.Perm M ∧ cost R L = n
  have ex : ∃ n, P n := ⟨_,M,List.Perm.refl _,rfl⟩
  obtain ⟨L,perm,val⟩ := Nat.find_spec ex
  exact ⟨L,perm,fun K hk => val ▸ Nat.find_min' ex ⟨K,hk.trans perm,rfl⟩⟩

private theorem append_cost (R : V → V → Prop) (A B : List V) :
    cost R (A++B) = cost R A + cost R B + (A.map (fun x => row R x B)).sum := by
  induction A with
  | nil => simp
  | cons a A ih => simp [row,List.sum_append,ih]; omega

theorem best_prefix {R : V → V → Prop} (A B : List V) (best : Best R (A++B)) : Best R A := by
  intro K perm
  have h := best _ (perm.append_right B)
  have eq := (perm.map (fun x => row R x B)).sum_eq
  rw [append_cost,append_cost] at h; omega

private theorem suffix {R : V → V → Prop} {x : V} {L : List V} (best : Best R (x::L)) : Best R L := by
  intro K perm
  have h := best _ (perm.cons x)
  have eq := (perm.map (back R x)).sum_eq
  change row R x L + cost R L ≤ row R x K + cost R K at h
  unfold row at h; omega

theorem chain {R : V → V → Prop} (ht : Tournament R) (L : List V) (nd : L.Nodup)
    (best : Best R L) : List.Chain' R L := by
  induction L with
  | nil => trivial
  | cons x L ih =>
    cases L with
    | nil => exact List.Chain.nil
    | cons y rest =>
      apply List.Chain.cons _ (ih (List.nodup_cons.mp nd).2 (suffix best))
      by_contra hxy
      have yx := (ht y x).mpr ⟨fun h => (List.nodup_cons.mp nd).1 (by simp [h]),hxy⟩
      have worse := best _ (List.Perm.swap x y rest)
      simp [row,back,hxy,yx] at worse
      omega

end SumnerLocal.MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed.SecondSite.Median

import Sumner_LeafCertificates

namespace SumnerLocal.ThreeArmBounds.Pivot.LeafCertificates
open MixedBrooms SinkExtension LeafTransfer Attachment.Graft
open MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed

theorem expanded {n t m K M : ℕ} (G : Edges n) (p : Fin n) (b : Bool)
    (H : Edges m) (f : Fin n ⊕ Fin t → Fin m) (flip : Bool) (inj : Function.Injective f)
    (oldarcs : G.all (fun a => decide (reflect flip (edge H) (f (.inl a.1)) (f (.inl a.2))))=true)
    (leaves : ∀ j : Fin t,if b then reflect flip (edge H) (f (.inl p)) (f (.inr j))
                         else reflect flip (edge H) (f (.inr j)) (f (.inl p)))
    (h : Universal (edge H) K) (room : K≤M) : Universal (Add (edge G) p b t) M := by
  have maps : ∀ u v, Add (edge G) p b t u v → reflect flip (edge H) (f u) (f v) := by
    rintro (u|u) (v|v) a
    · exact of_decide_eq_true (List.all_eq_true.mp oldarcs (u,v) a)
    · obtain ⟨rfl,rfl⟩ := a
      exact leaves v
    · obtain ⟨rfl,rfl⟩ := a
      exact leaves u
    · exact a.elim
  intro V _ R ht sz
  cases flip
  · obtain ⟨g,hg⟩ := h R ht (by omega)
    exact ⟨(⟨f,inj⟩ : _ ↪ _).trans g,fun i j a => hg _ _ (maps i j a)⟩
  · obtain ⟨g,hg⟩ := h (rev R) (tournament_reverse ht) (by omega)
    exact ⟨(⟨f,inj⟩ : _ ↪ _).trans g,fun i j a => hg _ _ (maps i j a)⟩

theorem complete {G : Edges 16} {p b a} (tail : PureTail G p b a)
    (base : Universal (edge G) 30)
    (small : ∀ t,0<t → t<a → Universal (Add (edge G) p b t) (30+2*t)) :
    PureTail G p b 0 := by
  intro t _ V _ R law room
  by_cases hit : a≤t
  · exact tail t hit R law room
  · cases t with
    | zero => exact add_zero p b (by exact @base) R law room
    | succ t => exact small (t+1) (by omega) (by omega) R law room

structure CompleteSite where
  id : String
  G : Edges 16
  pivot : Fin 16
  outgoing : Bool
  certified : PureTail G pivot outgoing 0

end SumnerLocal.ThreeArmBounds.Pivot.LeafCertificates

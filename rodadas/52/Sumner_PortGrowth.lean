import Sumner_ScoreSeed

namespace SumnerLocal.ThreeArmBounds.AdaptiveReserve.PortOrder
open MixedBrooms SinkExtension
open MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed

def Middle {X : Type} (D : X → X → Prop) (M lo hi : ℕ) :=
  ∀ (R : Fin M → Fin M → Prop), Tournament R →
    (∀ v,lo≤(nb R v).card ∧ (nb R v).card≤hi) → Embeds D R

theorem turn_middle {X : Type} {D E : X → X → Prop} {M a b c d : ℕ}
    (turn : ∀ u v,D u v → E v u) (reverse : Middle E M c d)
    (interval : ∀ i j : Fin M,i.val+j.val+1=M → a≤i.val → i.val≤b → c≤j.val ∧ j.val≤d) :
    Middle D M a b := by
  intro R ht scores
  have range (v : Fin M) := RootDegrees.degree_total R ht v
  simp only [Fintype.card_fin] at range
  have inside (v) : c≤(nb (rev R) v).card ∧ (nb (rev R) v).card≤d := by
    have t := range v
    exact interval ⟨(nb R v).card,by omega⟩ ⟨(nb (rev R) v).card,by omega⟩ (by dsimp; omega) (scores v).1 (scores v).2
  obtain ⟨f,h⟩ := reverse (rev R) (tournament_reverse ht) inside
  exact ⟨f,fun i j e => h j i (turn _ _ e)⟩

end SumnerLocal.ThreeArmBounds.AdaptiveReserve.PortOrder

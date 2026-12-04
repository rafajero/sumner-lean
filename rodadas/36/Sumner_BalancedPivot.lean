import Sumner_PivotScores
import Sumner_SubdividedLabels

namespace SumnerLocal.ThreeArmBounds.SubdividedStar
open Finset MixedBrooms SinkExtension
open MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed
open scoped BigOperators Classical

/-- A tournament of order 1 modulo 4 has a vertex of even outdegree. -/
theorem even_score (t : ℕ) (R : Fin (4*t+1) → Fin (4*t+1) → Prop) (ht : Tournament R) :
    ∃ v, (nb R v).card % 2=0 := by
  classical
  let d := fun i => (nb R i).card
  by_contra absent
  have odd (i) : d i % 2=1 := by
    have no : d i % 2 ≠ 0 := fun h => absent ⟨i,h⟩
    omega
  have sumOdd (S : Finset (Fin (4*t+1))) : (∑ i ∈ S, d i) % 2 = S.card % 2 := by
    induction S using Finset.induction_on with
    | empty => simp
    | @insert i S fresh ih =>
      rw [sum_insert fresh,card_insert_of_not_mem fresh,Nat.add_mod,odd,ih]
      omega
  have total := (Pivot.scores_valid R ht).total
  change 2*(∑ i, d i)=(4*t+1)*((4*t+1)-1) at total
  rw [Nat.add_sub_cancel] at total
  have algebra : (4*t+1)*(4*t)=2*(2*((4*t+1)*t)) := by
    rw [← Nat.mul_assoc 2 2 ((4*t+1)*t)]
    exact Nat.mul_left_comm _ _ _
  rw [algebra] at total
  have last := sumOdd univ
  rw [card_univ,Fintype.card_fin] at last
  omega

private theorem endpoint {V : Type} [Fintype V] (R : V → V → Prop) (ht : Tournament R)
    (t : ℕ) (y : V) (many : 2*t+2 ≤ (nb (rev R) y).card) : Present R t t := by
  classical
  let S := nb (rev R) y
  obtain ⟨x,xs,_,room⟩ := Attachment.degrees_on R ht S 0 (t+1) (by dsimp [S]; omega)
  let L := S.filter (R x)
  change t+1 ≤ L.card at room
  obtain ⟨z,zl⟩ := card_pos.mp (show 0<L.card by omega)
  have pred {v} (m : v∈S) : R v y := (mem_nb (rev R) y v).mp m
  obtain ⟨zs,xz⟩ := mem_filter.mp zl
  have spare := pred_card_le_card_erase (s:=S.erase x) (a:=z)
  rw [card_erase_of_mem xs] at spare
  apply from_pools ((ht _ _).mp (pred xs)).1 xz (pred zs) (L.erase z) ((S.erase x).erase z)
  · rw [card_erase_of_mem zl]; omega
  · change 2*t+2 ≤ S.card at many; omega
  · intro v h
    obtain ⟨vz,vl⟩ := mem_erase.mp h
    obtain ⟨vs,xv⟩ := mem_filter.mp vl
    exact ⟨xv,vz,((ht _ _).mp (pred vs)).1⟩
  · intro v h
    obtain ⟨vz,rest⟩ := mem_erase.mp h
    obtain ⟨vx,vs⟩ := mem_erase.mp rest
    exact ⟨pred vs,vz,vx⟩

/-- Embed the two stars independently around the middle vertex. -/
private theorem at_middle {V : Type} [Fintype V] (R : V → V → Prop) (ht : Tournament R)
    (t : ℕ) (pos : 0<t) (z : V) (hi : 2*t ≤ (nb (rev R) z).card)
    (ho : 2*t ≤ (nb R z).card) : Present R t t := by
  classical
  let A := nb (rev R) z
  let B := nb R z
  obtain ⟨x,xa,_,dx⟩ := Attachment.degrees_on R ht A 0 t (by dsimp [A]; omega)
  obtain ⟨y,yb,dy,_⟩ := Attachment.degrees_on R ht B t 0 (by dsimp [B]; omega)
  have pred {v} (h : v∈A) : R v z := (mem_nb (rev R) _ _).mp h
  have away {v} (h : v∈B) : R z v := (mem_nb R _ _).mp h
  have apart {u v} (ha : u∈A) (hb : v∈B) : u≠v := by
    intro eq
    exact ((ht _ _).mp (pred ha)).2 (eq.symm ▸ away hb)
  obtain ⟨L,subL,cl⟩ := le_card_iff_exists_subset_card.mp
    (show t ≤ (A.filter (R x)).card from dx)
  obtain ⟨I,subI,ci⟩ := le_card_iff_exists_subset_card.mp
    (show t ≤ (B.filter (fun v => R v y)).card from dy)
  have inL {v} (h : v∈L) := mem_filter.mp (subL h)
  have inI {v} (h : v∈I) := mem_filter.mp (subI h)
  refine ⟨x,z,y,apart xa yb,pred xa,away yb,L,I,cl,ci,
    disjoint_left.mpr (fun v lv iv => apart (inL lv).1 (inI iv).1 rfl),?_,?_⟩
  · intro v h
    exact ⟨(inL h).2,((ht _ _).mp (pred (inL h).1)).1,apart (inL h).1 yb⟩
  · intro v h
    exact ⟨(inI h).2,((ht _ _).mp (away (inI h).1)).1.symm,(apart xa (inI h).1).symm⟩

/-- With t positive leaves on each side, order 4t+1 = 2n−5 suffices. -/
theorem equal_sides (t : ℕ) (pos : 0<t) : Universal (Arc t t) (4*t+1) := by
  apply Pivot.of_exact
  intro R ht
  obtain ⟨z,even⟩ := even_score t R ht
  have total := RootDegrees.degree_total R ht z
  rw [Fintype.card_fin] at total
  apply labelled R ht
  by_cases low : 2*t+2 ≤ (nb (rev R) z).card
  · exact endpoint R ht t z low
  by_cases high : 2*t+2 ≤ (nb R z).card
  · exact swap (endpoint (rev R) (tournament_reverse ht) t z high)
  exact at_middle R ht t pos z (by omega) (by omega)

end SumnerLocal.ThreeArmBounds.SubdividedStar

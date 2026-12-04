import Sumner_SeededCore

namespace SumnerLocal.ThreeArmBounds.TwoParents
open Finset MixedBrooms SinkExtension Attachment.Graft
open MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed
open scoped Classical

noncomputable def external {V : Type} [Fintype V] (R : V → V → Prop) (b : Bool) (x y : V) :=
  (nb (orient R b) x).erase y

/-- Select images in the orientation of the central tree edge, for two leaf
sets which both attach in direction b. The two pools can overlap. -/
theorem select_pair {V : Type} [Fintype V] (R : V → V → Prop) (ht : Tournament R)
    (b edge : Bool) (k : ℕ) (room : 2*k+2≤Fintype.card V) :
    ∃ x y, orient R edge x y ∧ k≤(external R b x y).card ∧ k≤(external R b y x).card := by
  obtain ⟨x,y,h,hx,hy⟩ := FourWings.high_pair (rev (orient R b)) (tournament_reverse (orient_law ht b)) k room
  have ne := ((tournament_reverse (orient_law ht b) _ _).mp h).1
  by_cases ok : orient R edge x y
  · exact ⟨x,y,ok,hx,hy⟩
  · exact ⟨y,x,(orient_law ht edge _ _).mpr ⟨ne.symm,ok⟩,hy,hx⟩

/-- Sumner's order with semidegree |core|-1. No images of either parent
are prescribed by the caller. The marked parents are adjacent and their
respective leaves attach in the same direction. -/
theorem same_direction (T : SignedTree) (c : T.X) (nr : c≠T.root) (pc : T.par c=T.root)
    (b : Bool) (r s : ℕ) {V : Type} [Fintype V] (R : V → V → Prop) (ht : Tournament R)
    (room : 2*(Fintype.card T.X+r+s)-2≤Fintype.card V)
    (degree : Deferred.Semidegree R (Fintype.card T.X-1)) :
    Embeds (@Arc T.X r s T.Arc T.root c b b) R := by
  classical
  have card2 : 2≤Fintype.card T.X := by
    have bound := (show ({c,T.root} : Finset T.X).card≤Fintype.card T.X from card_le_univ _)
    simpa [nr] using bound
  let k := (Fintype.card T.X-2)+r+s
  obtain ⟨x,y,xy,dx,dy⟩ := select_pair R ht b (T.up c) k (by dsimp [k]; omega)
  have ne := ((orient_law ht (T.up c) _ _).mp xy).1
  let K : Finset T.X := {T.root,c}
  let f₀ (i : T.X) := if i=c then y else x
  have fc : f₀ c=y := if_pos rfl
  have fr : f₀ T.root=x := if_neg nr.symm
  have mem (i) : i∈K ↔ i=T.root ∨ i=c := by simp [K]
  have cr : T.root∈K := (mem _).mpr (.inl rfl)
  have cc : c∈K := (mem _).mpr (.inr rfl)
  obtain ⟨f,agree,edges⟩ := grow_from T R ht K cr (by
    intro i hi; rcases (mem i).mp hi with rfl|rfl
    · simpa only [T.tree.root_parent] using cr
    · rw [pc]; exact cr) f₀ (by
    intro i hi j hj eq
    rcases (mem i).mp hi with rfl|rfl <;> rcases (mem j).mp hj with rfl|rfl <;> simp_all)
    (by
      intro i hi ir; rcases (mem i).mp hi with eq|rfl
      · exact False.elim (ir eq)
      · rwa [pc,fr,fc]) degree
  have fx := (agree _ cr).trans fr
  have fy := (agree _ cc).trans fc
  let A := external R b x y
  let B := external R b y x
  have union := dx.trans (card_le_card (show A⊆A∪B from subset_union_left _ _))
  have fits := reserve R ht f T.root c nr.symm b b r s A B (by
    intro t h; rw [fx,fy]; exact ⟨(mem_erase.mp h).1,(mem_nb _ _ _).mp (mem_erase.mp h).2⟩)
    (by intro t h; rw [fx,fy]; exact ⟨(mem_erase.mp h).1,(mem_nb _ _ _).mp (mem_erase.mp h).2⟩)
    (by change k≤A.card at dx; dsimp [k] at dx; omega)
    (by change k≤B.card at dy; dsimp [k] at dy; omega)
    (by dsimp [k] at union; omega)
  obtain ⟨g,_,h⟩ := extend R f edges T.root c b b r s fits.1 fits.2.1 fits.2.2
  exact ⟨g,h⟩

end SumnerLocal.ThreeArmBounds.TwoParents

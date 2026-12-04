import Sumner_UnequalStars
import Sumner_FanSharp

namespace SumnerLocal.ThreeArmBounds.DoubleStar.Unequal
open Finset MixedBrooms
open MixedBrooms.Attachment.Turn.Labels
open scoped Classical

abbrev Vertex (a b : ℕ) := (Unit ⊕ Fin a) ⊕ (Unit ⊕ Fin b)
def left (a b : ℕ) : Vertex a b := .inl (.inl ())
def right (a b : ℕ) : Vertex a b := .inr (.inl ())
def outLeaf {a b : ℕ} (i : Fin a) : Vertex a b := .inl (.inr i)
def inLeaf {a b : ℕ} (i : Fin b) : Vertex a b := .inr (.inr i)

def Arc (a b : ℕ) (u v : Vertex a b) : Prop :=
  (u = left a b ∧ v = right a b) ∨ (∃ i, u = left a b ∧ v = outLeaf i) ∨
    ∃ i, u = inLeaf i ∧ v = right a b

def Embeds {V : Type} (R : V → V → Prop) (a b : ℕ) : Prop :=
  ∃ f : Vertex a b ↪ V, ∀ u v, Arc a b u v → R (f u) (f v)

theorem order (a b : ℕ) : Fintype.card (Vertex a b) = a+b+2 := by simp [Vertex]; omega

theorem labelled_iff {V : Type} [Fintype V] (R : V → V → Prop) (ht : Tournament R) (a b : ℕ) :
    PresentAB R a b ↔ Embeds R a b := by
  classical
  constructor
  · rintro ⟨x,y,L,I,xy,cl,ci,dis,hl,hi⟩
    let point (v : V) : Unit ↪ V := ⟨fun _ => v,fun _ _ _ => Subsingleton.elim _ _⟩
    let enum (k : ℕ) (A : Finset V) (sz : A.card = k) : Fin k ≃ (↑A : Type) :=
      Fintype.equivOfCardEq (by rw [Fintype.card_fin,Fintype.card_coe,sz])
    let l : Fin a ↪ V := (enum a L cl).toEmbedding.trans (Function.Embedding.subtype _)
    let i : Fin b ↪ V := (enum b I ci).toEmbedding.trans (Function.Embedding.subtype _)
    have ml (j : Fin a) : l j ∈ L := (enum a L cl j).property
    have mi (j : Fin b) : i j ∈ I := (enum b I ci j).property
    let u := combine (point x) l (fun _ j => ((ht _ _).mp (hl _ (ml j)).1).1)
    let v := combine (point y) i (fun _ j => ((ht _ _).mp (hi _ (mi j)).1).1.symm)
    have sep (j : Unit ⊕ Fin a) (h : Unit ⊕ Fin b) : u j ≠ v h := by
      rcases j with _|j <;> rcases h with _|h
      · exact ((ht _ _).mp xy).1
      · exact (hi _ (mi h)).2.symm
      · exact (hl _ (ml j)).2
      · intro eq; exact disjoint_left.mp dis (ml j) (eq ▸ mi h)
    refine ⟨combine u v sep,?_⟩
    rintro p q (⟨rfl,rfl⟩|⟨j,rfl,rfl⟩|⟨j,rfl,rfl⟩)
    · exact xy
    · exact (hl _ (ml j)).1
    · exact (hi _ (mi j)).1
  · rintro ⟨f,edges⟩
    let l : Fin a ↪ V := ⟨fun j => f (outLeaf j),fun _ _ e => Sum.inr.inj (Sum.inl.inj (f.injective e))⟩
    let i : Fin b ↪ V := ⟨fun j => f (inLeaf j),fun _ _ e => Sum.inr.inj (Sum.inr.inj (f.injective e))⟩
    refine ⟨f (left a b),f (right a b),univ.map l,univ.map i,
      edges _ _ (Or.inl ⟨rfl,rfl⟩),by simp,by simp,?_,?_,?_⟩
    · apply disjoint_left.mpr
      intro z zl zi
      obtain ⟨j,_,rfl⟩ := mem_map.mp zl
      obtain ⟨k,_,eq⟩ := mem_map.mp zi
      exact Sum.noConfusion (f.injective eq)
    · intro z hz
      obtain ⟨j,_,rfl⟩ := mem_map.mp hz
      exact ⟨edges _ _ (Or.inr (Or.inl ⟨j,rfl,rfl⟩)),fun e => Sum.noConfusion (f.injective e)⟩
    · intro z hz
      obtain ⟨j,_,rfl⟩ := mem_map.mp hz
      exact ⟨edges _ _ (Or.inr (Or.inr ⟨j,rfl,rfl⟩)),fun e => Sum.noConfusion (f.injective e)⟩

theorem at_sumner {V : Type} [Fintype V] (R : V → V → Prop) (ht : Tournament R) (a b : ℕ)
    (room : 2*Fintype.card (Vertex a b)-2 ≤ Fintype.card V) : Embeds R a b := by
  rw [order] at room
  exact (labelled_iff R ht a b).mp (sumner_bound R ht a b (by omega))

theorem at_two_less {V : Type} [Fintype V] (R : V → V → Prop) (ht : Tournament R) (a b : ℕ)
    (pa : 1 ≤ a) (pb : 1 ≤ b) (room : 2*Fintype.card (Vertex a b)-4 ≤ Fintype.card V) : Embeds R a b := by
  rw [order] at room
  exact (labelled_iff R ht a b).mp (two_saved R ht a b pa pb (by omega))

theorem two_three_in_ten {V : Type} [Fintype V] (R : V → V → Prop) (ht : Tournament R)
    (room : 10 ≤ Fintype.card V) : Embeds R 2 3 ∧ Embeds R 3 2 := by
  constructor
  · exact (labelled_iff R ht 2 3).mp (two_saved R ht 2 3 (by decide) (by decide) room)
  · exact (labelled_iff R ht 3 2).mp (two_saved R ht 3 2 (by decide) (by decide) room)

/-- Universal cutoff for this particular labelled target. -/
def Universal (a b N : ℕ) : Prop := ∀ {V : Type} [Fintype V] (R : V → V → Prop),
  Tournament R → N ≤ Fintype.card V → Embeds R a b

private theorem out_fan {V : Type} [Fintype V] {R : V → V → Prop} (ht : Tournament R)
    {a b : ℕ} (present : PresentAB R a b) : Attachment.PathFan.Fan R univ 0 (a+1) := by
  classical
  obtain ⟨x,y,L,_,xy,cl,_,_,hl,_⟩ := present
  have no : y ∉ L := fun h => (hl y h).2 rfl
  refine ⟨x,[],insert y L,rfl,by simp,List.Chain.nil,by simp,by rw [card_insert_of_not_mem no,cl],?_⟩
  intro z hz
  have edge : R x z := (mem_insert.mp hz).elim (fun e => e ▸ xy) (fun l => (hl z l).1)
  exact ⟨mem_univ _,by simpa using ((ht x z).mp edge).1.symm,edge⟩

/-- A center of degree max(a,b)+1 rules out a regular tournament on
    2*max(a,b)+1 vertices, using the sharp out-fan obstruction from round 16. -/
theorem necessary (a b N : ℕ) (all : Universal a b N) : 2*max a b+2 ≤ N := by
  have leftFan : Attachment.PathFan.ForcesFan 0 (a+1) N := fun _ _ R ht room =>
    out_fan ht ((labelled_iff R ht a b).mpr (all R ht room))
  have rightFan : Attachment.PathFan.ForcesFan 0 (b+1) N := by
    intro V _ R ht room
    let E := fun x y => R y x
    have law : Tournament E := tournament_reverse ht
    exact out_fan ht (swap ((labelled_iff E law a b).mpr (all E law room)))
  have l := (Attachment.PathFan.exact_fan_order 0 (a+1) N (by omega)).mp leftFan
  have r := (Attachment.PathFan.exact_fan_order 0 (b+1) N (by omega)).mp rightFan
  rcases le_total a b with h | h
  · rw [max_eq_right h]; omega
  · rw [max_eq_left h]; omega

theorem one_side_exact (a b N : ℕ) (pa : 1 ≤ a) (pb : 1 ≤ b) (one : a = 1 ∨ b = 1) :
    Universal a b N ↔ 2*max a b+2 ≤ N := by
  refine ⟨necessary a b N,?_⟩
  intro cutoff V _ R ht room
  apply (labelled_iff R ht a b).mp (two_saved R ht a b pa pb ?_)
  rcases one with rfl | rfl
  · rw [max_eq_right pb] at cutoff; omega
  · rw [max_eq_left pa] at cutoff; omega

/-- Sharp worst-case cutoff at every order within the positive two-sided family. -/
theorem uniform_exact (n N : ℕ) (size : 4 ≤ n) :
    (∀ a b, 1 ≤ a → 1 ≤ b → a+b+2 = n → Universal a b N) ↔ 2*n-4 ≤ N := by
  constructor
  · intro all
    have pos : 1 ≤ n-3 := by omega
    have limit := necessary 1 (n-3) N (all 1 (n-3) (by decide) pos (by omega))
    rw [max_eq_right pos] at limit; omega
  · intro cutoff a b pa pb order V _ R ht room
    exact (labelled_iff R ht a b).mp (two_saved R ht a b pa pb (by omega))

end SumnerLocal.ThreeArmBounds.DoubleStar.Unequal

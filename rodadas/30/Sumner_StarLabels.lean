import Sumner_DoubleStar

namespace SumnerLocal.ThreeArmBounds.DoubleStar
open Finset MixedBrooms
open MixedBrooms.Attachment.Turn.Labels
open scoped Classical

abbrev Labels (k : ℕ) := (Unit ⊕ Fin k) ⊕ (Unit ⊕ Fin k)
def centerL (k : ℕ) : Labels k := .inl (.inl ())
def centerR (k : ℕ) : Labels k := .inr (.inl ())
def leafL {k : ℕ} (i : Fin k) : Labels k := .inl (.inr i)
def leafR {k : ℕ} (i : Fin k) : Labels k := .inr (.inr i)
def Arc (k : ℕ) (u v : Labels k) :=
  (u=centerL k ∧ v=centerR k) ∨ (∃ i, u=centerL k ∧ v=leafL i) ∨
    ∃ i, u=leafR i ∧ v=centerR k

theorem order (k : ℕ) : Fintype.card (Labels k)=2*k+2 := by simp [Labels]; omega

/-- The two-center/leaf-set formulation is exactly the injective, arc-preserving
embedding of the labelled tree. -/
theorem labelled_iff {V : Type} [Fintype V] (R : V → V → Prop) (ht : Tournament R) (k : ℕ) :
    Present R k ↔ ∃ f : Labels k ↪ V, ∀ u v, Arc k u v → R (f u) (f v) := by
  classical
  constructor
  · rintro ⟨x,y,L,I,xy,cl,ci,dis,hl,hi⟩
    let point (v : V) : Unit ↪ V := ⟨fun _ => v,fun _ _ _ => Subsingleton.elim _ _⟩
    let enum (A : Finset V) (sz : A.card=k) : Fin k ≃ (↑A : Type) :=
      Fintype.equivOfCardEq (by rw [Fintype.card_fin,Fintype.card_coe,sz])
    let l : Fin k ↪ V := (enum L cl).toEmbedding.trans (Function.Embedding.subtype _)
    let i : Fin k ↪ V := (enum I ci).toEmbedding.trans (Function.Embedding.subtype _)
    have ml (j : Fin k) : l j∈L := (enum L cl j).property
    have mi (j : Fin k) : i j∈I := (enum I ci j).property
    let a := combine (point x) l (fun _ j => ((ht _ _).mp (hl _ (ml j)).1).1)
    let b := combine (point y) i (fun _ j => ((ht _ _).mp (hi _ (mi j)).1).1.symm)
    have sep (j h : Unit ⊕ Fin k) : a j≠b h := by
      rcases j with _|j <;> rcases h with _|h
      · exact ((ht _ _).mp xy).1
      · exact (hi _ (mi h)).2.symm
      · exact (hl _ (ml j)).2
      · intro eq; exact disjoint_left.mp dis (ml j) (eq ▸ mi h)
    let f := combine a b sep
    refine ⟨f,?_⟩
    rintro u v (⟨rfl,rfl⟩|⟨j,rfl,rfl⟩|⟨j,rfl,rfl⟩)
    · exact xy
    · exact (hl _ (ml j)).1
    · exact (hi _ (mi j)).1
  · rintro ⟨f,edges⟩
    let a : Fin k ↪ V := ⟨fun j => f (leafL j),fun u v e => Sum.inr.inj (Sum.inl.inj (f.injective e))⟩
    let b : Fin k ↪ V := ⟨fun j => f (leafR j),fun u v e => Sum.inr.inj (Sum.inr.inj (f.injective e))⟩
    refine ⟨f (centerL k),f (centerR k),univ.map a,univ.map b,
      edges _ _ (Or.inl ⟨rfl,rfl⟩),by simp,by simp,?_,?_,?_⟩
    · apply disjoint_left.mpr
      intro v av bv
      obtain ⟨j,_,rfl⟩ := mem_map.mp av
      obtain ⟨q,_,same⟩ := mem_map.mp bv
      exact Sum.noConfusion (f.injective same)
    · intro v mem
      obtain ⟨j,_,rfl⟩ := mem_map.mp mem
      exact ⟨edges _ _ (Or.inr (Or.inl ⟨j,rfl,rfl⟩)),fun e => Sum.noConfusion (f.injective e)⟩
    · intro v mem
      obtain ⟨j,_,rfl⟩ := mem_map.mp mem
      exact ⟨edges _ _ (Or.inr (Or.inr ⟨j,rfl,rfl⟩)),fun e => Sum.noConfusion (f.injective e)⟩

theorem exact_labelled (N : ℕ) :
    (∀ {V : Type} [Fintype V] (R : V → V → Prop), Tournament R → N≤Fintype.card V →
      ∃ f : Labels 2 ↪ V, ∀ u v, Arc 2 u v → R (f u) (f v)) ↔ 8≤N := by
  rw [←exact_eight]; constructor
  · intro a U _ R ht n; exact (labelled_iff R ht 2).mpr (a R ht n)
  · intro a U _ R ht n; exact (labelled_iff R ht 2).mp (a R ht n)

end SumnerLocal.ThreeArmBounds.DoubleStar

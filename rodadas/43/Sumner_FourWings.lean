import Sumner_AlternatingForest

namespace SumnerLocal.ThreeArmBounds.FourWings
open Finset MixedBrooms SinkExtension
open MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed
open scoped Classical

/-- The outer and inner spine vertices, then their respective private leaves. -/
abbrev Wing (outer inner : ℕ) := Bool ⊕ (Fin outer ⊕ Fin inner)
abbrev tip {a p : ℕ} : Wing a p := .inl false
abbrev joint {a p : ℕ} : Wing a p := .inl true

def parent {a p} : Wing a p → Wing a p
  | .inl _ | .inr (.inr _) => joint
  | .inr (.inl _) => tip

def inward {a p} (i j : Wing a p) : Prop := i≠joint ∧ parent i=j
abbrev Nodes (a p q b : ℕ) := Wing a p ⊕ Wing b q

/-- The only crossing edge is w → v. All left edges point in and right edges out. -/
def Arc {a p q b} : Nodes a p q b → Nodes a p q b → Prop
  | .inl u, .inl v => inward u v
  | .inr u, .inr v => inward v u
  | .inr u, .inl v => u=joint ∧ v=joint
  | .inl _, .inr _ => False

@[simp] theorem wing_card (a p) : Fintype.card (Wing a p)=a+p+2 := by
  simp only [Wing,Fintype.card_sum,Fintype.card_bool,Fintype.card_fin]; omega
@[simp] theorem order (a p q b) : Fintype.card (Nodes a p q b)=a+p+q+b+4 := by
  change Fintype.card (Wing a p ⊕ Wing b q)=_
  rw [Fintype.card_sum,wing_card,wing_card]; omega

theorem flip {a p q b} (i j : Nodes a p q b) : Arc i j ↔ Arc j.swap i.swap := by
  cases i <;> cases j <;> simp [Arc,and_comm]

private def depth {a p} : Wing a p → ℕ
  | .inl true => 0
  | .inl false | .inr (.inr _) => 1
  | .inr (.inl _) => 2

/-- The wing is an out-arborescence with a nonterminal root, even for zero leaf counts. -/
theorem outward (b q : ℕ) : Universal (fun x y : Wing b q => inward y x) (2*(b+q+1)) := by
  let A := Plan.fromParent (@joint b q) parent depth rfl (by
    rintro ((_|_)|i|j) ne <;> simp_all [depth,parent,joint,tip])
  have child : (tip : Wing b q) ∈ A.kids A.root := (A.mem _ _).mpr ⟨(by intro h; cases h),rfl⟩
  have absent : A.root∉A.tips := by
    intro h
    rw [(A.mem_tips _).mp h] at child
    exact List.not_mem_nil _ child
  classical
  have fewer := card_le_card (show A.tips⊆univ.erase A.root from fun i hi =>
    mem_erase.mpr ⟨fun eq => absent (eq ▸ hi),mem_univ _⟩)
  rw [card_erase_of_mem (mem_univ A.root),card_univ] at fewer
  have sz : Fintype.card A.Node=b+q+2 := wing_card b q
  intro V _ R ht room
  obtain ⟨f,h⟩ := A.embed R ht (by omega)
  exact ⟨f, fun x y xy => (h x).1 y ((A.mem _ _).mpr ⟨xy.1,xy.2⟩)⟩

noncomputable def predPool {V : Type} [Fintype V] (R : V → V → Prop) (x y : V) :=
  (nb (rev R) x).erase y

theorem pred_mem {V : Type} [Fintype V] {R : V → V → Prop} {x y t : V} :
    t∈predPool R x y ↔ t≠y ∧ R t x := by
  simp only [predPool,mem_erase,mem_nb]

/-- Both ends of one arc have k predecessors outside the two endpoints. -/
theorem high_pair {V : Type} [Fintype V] (R : V → V → Prop) (ht : Tournament R) (k : ℕ)
    (room : 2*k+2≤Fintype.card V) : ∃ x y, R x y ∧
      k≤(predPool R x y).card ∧ k≤(predPool R y x).card := by
  classical
  obtain ⟨s,_,_,high⟩ := Attachment.degrees_on (rev R) (tournament_reverse ht) univ 0 (k+1)
    (by rw [card_univ]; omega)
  change k+1≤(nb (rev R) s).card at high
  let S := (univ : Finset V).erase s
  have size : S.card=Fintype.card V-1 := by simp [S]
  obtain ⟨t,ts,_,low⟩ := Attachment.degrees_on (rev R) (tournament_reverse ht) S 0 k (by omega)
  have ne := (mem_erase.mp ts).1
  have atS : k≤(predPool R s t).card := by
    have e := pred_card_le_card_erase (s:=nb (rev R) s) (a:=t)
    unfold predPool; omega
  have atT : k≤(predPool R t s).card := low.trans (card_le_card (by
    intro i hi
    obtain ⟨iS,ti⟩ := mem_filter.mp hi
    exact pred_mem.mpr ⟨(mem_erase.mp iS).1,ti⟩))
  by_cases st : R s t
  · exact ⟨s,t,st,atS,atT⟩
  · exact ⟨t,s,(ht t s).mpr ⟨ne,st⟩,atT,atS⟩

end SumnerLocal.ThreeArmBounds.FourWings

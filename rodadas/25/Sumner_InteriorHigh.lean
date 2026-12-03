import Sumner_WindowGrowth

namespace SumnerLocal.MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed.SecondSite.Interior
open Finset Graft

abbrev Slots (d : ℕ) := Fin 3 ⊕ (Fin (d+1) ⊕ Fin 6)
noncomputable abbrev triple {d : ℕ} (i : Fin 3) : Slots d := .inl i
noncomputable abbrev line {d : ℕ} (i : Fin (d+1)) : Slots d := .inr (.inl i)
noncomputable abbrev side {d : ℕ} (i : Fin 6) : Slots d := .inr (.inr i)

/-- Reserve b, t and the leaf x entering b, then land a copy of the old
directed stem on another predecessor of b. -/
theorem high_slots {V : Type} [Fintype V] (R : V → V → Prop) (ht : Tournament R)
    (d : ℕ) {b t : V} (bt : R b t) (many : d+5 ≤ (nb (rev R) b).card)
    (room : 2*d+12 ≤ Fintype.card V) :
    ∃ f : Slots d ↪ V, f (triple 1) = t ∧ R (f (triple 0)) (f (triple 1)) ∧
      R (f (triple 2)) (f (triple 0)) ∧ R (f (line (Fin.last d))) (f (triple 0)) ∧
      (∀ i : Fin d, R (f (line i.castSucc)) (f (line i.succ))) ∧
      Run.Core R (f (line 0)) (fun i => f (side i)) := by
  classical
  let P := nb (rev R) b
  change d+5 ≤ P.card at many
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < P.card by omega)
  have xb := (mem_nb (rev R) b x).mp hx
  have bx := ((ht _ _).mp xb).1.symm
  have tx : t ≠ x := fun eq => ((ht _ _).mp bt).2 (eq ▸ xb)
  let three : Fin 3 ↪ V := ⟨[b,t,x].get,List.nodup_iff_injective_get.mp (by
    simp [List.nodup_cons,((ht _ _).mp bt).1,bx,tx])⟩
  let D := ({b,t,x} : Finset V)ᶜ
  let Q := P.erase x
  have sub : Q ⊆ D := by
    intro i hi
    obtain ⟨ix,ip⟩ := mem_erase.mp hi
    have ib := (mem_nb (rev R) b i).mp ip
    have it : i ≠ t := fun eq => ((ht _ _).mp bt).2 (eq ▸ ib)
    simpa [D] using And.intro ((ht _ _).mp ib).1 (And.intro it ix)
  have marks : d+4 ≤ (restrictMarks D Q).card := by
    rw [card_restrict,inter_eq_right.mpr sub]; change d+4 ≤ (P.erase x).card
    rw [card_erase_of_mem hx]; change d+5 ≤ P.card at many; omega
  have space : 2*d+9 ≤ D.card := by
    simp [D,Finset.card_compl,Finset.card_insert_of_not_mem,((ht _ _).mp bt).1,bx,tx]; omega
  let rel (i j : {v // v ∈ D}) := R i.val j.val
  obtain ⟨s,sm,copy⟩ := short_run d _ rel (induced ht D) (restrictMarks D Q) marks (by simpa using space)
  obtain ⟨l,k,sep,root,chain,pg,pc,yg,ac,bc,cz⟩ := Run.witness_iff.mpr copy
  let old := combine l k sep
  let val : {v // v ∈ D} ↪ V := ⟨Subtype.val,Subtype.val_injective⟩
  have apart (i : Fin 3) (j) : three i ≠ (old.trans val) j := by
    have hj := (old j).property
    change (old j).val ∈ ({b,t,x} : Finset V)ᶜ at hj
    have inList : three i ∈ [b,t,x] := List.get_mem _ _ _
    intro eq
    apply (mem_compl.mp hj)
    change three i = (old j).val at eq
    rw [← eq]; simpa using inList
  let f := combine three (old.trans val) apart
  have sb : R (l (Fin.last d)).val b := by
    rw [show l (Fin.last d) = s from root]
    exact (mem_nb (rev R) b _).mp (mem_erase.mp (mem_filter.mp sm).2).2
  exact ⟨f,rfl,bt,xb,sb,chain,pg,pc,yg,ac,bc,cz⟩

end SumnerLocal.MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed.SecondSite.Interior

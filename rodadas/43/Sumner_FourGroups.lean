import Sumner_FourWings

namespace SumnerLocal.ThreeArmBounds.FourWings
open Finset MixedBrooms SinkExtension
open MixedBrooms.Attachment.Turn.Labels
open MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed
open scoped Classical

private theorem dominant (a p q b : ℕ) (larger : b+q≤a+p) :
    Universal (@Arc a p q b) (2*(a+p+q+b+4)-2) := by
  classical
  intro V _ R ht room
  let k := a+p+b+q+2
  obtain ⟨x,y,xy,dx,dy⟩ := high_pair R ht k (by dsimp [k]; omega)
  let A := predPool R x y
  let B := predPool R y x
  have xyne := ((ht x y).mp xy).1
  have ain {t : V} (h : t∈A) : t≠x ∧ t≠y ∧ R t x :=
    ⟨((ht _ _).mp (pred_mem.mp h).2).1,(pred_mem.mp h).1,(pred_mem.mp h).2⟩
  have bin {t : V} (h : t∈B) : t≠x ∧ t≠y ∧ R t y :=
    ⟨(pred_mem.mp h).1,((ht _ _).mp (pred_mem.mp h).2).1,(pred_mem.mp h).2⟩
  obtain ⟨g,edges⟩ := outward b q (fun u v : (↑B : Type) => R u.val v.val)
    (tournament_pull ht Subtype.val_injective) (by rw [Fintype.card_coe]; change k≤B.card at dy; dsimp [k] at dy; omega)
  let f : Wing b q ↪ V := g.trans (Function.Embedding.subtype _)
  let used := univ.map f
  have size : used.card=b+q+2 := by simp [used]; omega
  have usedF (i) : f i∈used := mem_map.mpr ⟨i,mem_univ _,rfl⟩
  have inB (i) : f i∈B := (g i).property
  have aroom := le_card_sdiff used A
  have broom := le_card_sdiff used B
  change k≤A.card at dx
  change k≤B.card at dy
  dsimp [k] at dx dy
  obtain ⟨I,iA,ci⟩ := le_card_iff_exists_subset_card.mp (show a≤(A\used).card by omega)
  have next := le_card_sdiff I (B\used)
  obtain ⟨J,jB,cj⟩ := le_card_iff_exists_subset_card.mp (show p≤((B\used)\I).card by omega)
  let la := labels I ci
  let lp := labels J cj
  have inI (i) : la i∈I := labels_mem I ci i
  have af (i) := mem_sdiff.mp (iA (inI i))
  have jf (j) := mem_sdiff.mp (jB (labels_mem J cj j))
  have pf (j) := mem_sdiff.mp (jf j).1
  let leaf := combine la lp (fun i j eq => (jf j).2 (eq ▸ inI i))
  let piv : Bool ↪ V := ⟨fun t => if t then y else x,by
    rintro (_|_) (_|_) eq <;> simp_all⟩
  let left := combine piv leaf (by
    rintro (_|_) (i|j)
    · exact (ain (af i).1).1.symm
    · exact (bin (pf j).1).1.symm
    · exact (ain (af i).1).2.1.symm
    · exact (bin (pf j).1).2.1.symm)
  let full := combine left f (by
    rintro ((_|_)|i|j) s
    · exact (bin (inB s)).1.symm
    · exact (bin (inB s)).2.1.symm
    · intro eq; exact (af i).2 (eq ▸ usedF s)
    · intro eq; exact (pf j).2 (eq ▸ usedF s))
  refine ⟨full,?_⟩
  rintro (i|s) (j|t) h
  · obtain ⟨ne,eq⟩ := h
    subst j
    rcases i with ((_ | _) | i | j)
    · exact xy
    · exact False.elim (ne rfl)
    · exact (ain (af i).1).2.2
    · exact (bin (pf j).1).2.2
  · exact False.elim h
  · obtain ⟨rfl,rfl⟩ := h
    exact (bin (inB joint)).2.2
  · exact edges _ _ h

/-- Four independent natural multiplicities. Empty leaf groups are permitted. -/
theorem at_sumner (a p q b : ℕ) : Universal (@Arc a p q b) (2*(a+p+q+b+4)-2) := by
  rcases le_total (b+q) (a+p) with h|h
  · exact @dominant a p q b h
  · intro V _ R ht room
    obtain ⟨f,e⟩ := dominant b q p a h (fun x y => R y x) (tournament_reverse ht) (by omega)
    exact ⟨(Equiv.sumComm _ _).toEmbedding.trans f,fun i j ij => e _ _ ((flip i j).mp ij)⟩

theorem sumner_by_order (a p q b) : Universal (@Arc a p q b) (2*Fintype.card (Nodes a p q b)-2) := by
  rw [order]; exact @at_sumner a p q b

end SumnerLocal.ThreeArmBounds.FourWings

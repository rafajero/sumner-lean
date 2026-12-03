import Sumner_MarkedScore
import Sumner_LeanRun

namespace SumnerLocal.MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy
open Finset Graft

/-- Root w and old root g both point to v in orientation d. There are also
t distinct private leaves pointing to v in that same orientation. -/
noncomputable def bend (d : Bool) (A : Shape) (t : ℕ) : Shape :=
  let B := extend d A
  ⟨Fin t ⊕ B.Nodes,inferInstance,.inr B.root,fun i j =>
    (∃ u v, i = .inr u ∧ j = .inr v ∧ B.arc u v) ∨
    orient (fun x y => (∃ a, x = .inl a) ∧ y = .inr (.inl true)) d i j⟩

private theorem build {U : Type} [Fintype U] {A : Shape} {R : U → U → Prop}
    {d : Bool} {w v : U} (wv : orient R d w v) (ne : w ≠ v)
    {t : ℕ} (leaves : Fin t ↪ U) (lv : ∀ i, orient R d (leaves i) v)
    (lw : ∀ i, leaves i ≠ w) (apart : ∀ i, leaves i ≠ v)
    (f : A.Nodes ↪ U) (fw : ∀ i, f i ≠ w) (fv : ∀ i, f i ≠ v)
    (disj : ∀ i j, leaves i ≠ f j) (gv : orient R d (f A.root) v)
    (arcs : ∀ i j, A.arc i j → R (f i) (f j)) : Copy (bend d A t) U R w := by
  let head : Bool ↪ U := ⟨fun b => if b then v else w,by
    intro b c h; cases b <;> cases c <;> simp_all⟩
  let body := combine head f (by intro b i; cases b <;> first | exact (fw i).symm | exact (fv i).symm)
  let all := combine leaves body (by
    intro i j; cases j with
    | inl b => cases b <;> first | exact lw i | exact apart i
    | inr j => exact disj i j)
  refine ⟨all,rfl,?_⟩
  intro i j edge
  rcases edge with ⟨x,y,rfl,rfl,xy⟩ | edge
  · rcases xy with ⟨x,y,rfl,rfl,xy⟩ | xy
    · exact arcs x y xy
    · cases d <;> rcases xy with ⟨rfl|rfl,rfl⟩ <;> first | exact wv | exact gv
  · cases d <;> obtain ⟨⟨a,ea⟩,ec⟩ := edge <;> rw [ea,ec] <;> exact lv a

/-- Set aside the bend and all its leaves; put the old root into one of
the remaining incoming neighbours of v. -/
theorem marked_bend {A : Shape} {m N n s : ℕ} (good : Guaranteed (Copy A) m N)
    (d : Bool) (t : ℕ) (room : N+t+2 ≤ n) (test : ScoreTest n s (m+t+1)) :
    Guaranteed (Copy (bend d A t)) s n := by
  classical
  intro U _ R ht M hm size
  let H := orient R d
  have law : Tournament H := orient_law ht d
  obtain ⟨w,wm,v,wv,many⟩ := accessible H law M (by omega) hm size test
  have ne := ((law _ _).mp wv).1
  let P := LeafSlots.nb (fun i j => H j i) v
  have mem (x : U) : x ∈ P ↔ H x v := by simp [P,LeafSlots.nb]
  have pw := (mem w).mpr wv
  have space : m+t ≤ (P.erase w).card := by rw [card_erase_of_mem pw]; change m+t+1 ≤ P.card at many; omega
  obtain ⟨L,sub,cl⟩ := le_card_iff_exists_subset_card.mp (show t ≤ (P.erase w).card by omega)
  let Q := P.erase w \ L
  have cq : m ≤ Q.card := by rw [show Q = _ from rfl,card_sdiff sub,cl]; omega
  let D := (insert w (insert v L))ᶜ
  have ok (z : U) : z ∈ D ↔ z ≠ w ∧ z ≠ v ∧ z ∉ L := by simp [D,not_or]
  have qd : Q ⊆ D := by
    intro z hz
    obtain ⟨zp,zl⟩ := mem_sdiff.mp hz
    obtain ⟨zw,zp⟩ := mem_erase.mp zp
    exact (ok z).mpr ⟨zw,((law _ _).mp ((mem z).mp zp)).1,zl⟩
  let inc : {x // x ∈ Q} ↪ {x // x ∈ D} :=
    ⟨fun x => ⟨x.val,qd x.property⟩,fun _ _ h => Subtype.ext (congrArg (fun z : {x // x ∈ D} => z.val) h)⟩
  let rel (x y : {x // x ∈ D}) := R x.val y.val
  have tour : Tournament rel := by
    intro x y; change R x.val y.val ↔ x ≠ y ∧ ¬ R y.val x.val
    rw [ht]; exact and_congr_left (fun _ => not_congr Subtype.ext_iff.symm)
  have dc : N ≤ Fintype.card {x // x ∈ D} := by
    rw [Fintype.card_coe,show D = _ from rfl,card_compl]
    have := card_insert_le w (insert v L); have := card_insert_le v L; omega
  obtain ⟨g,hg,f,root,arcs⟩ := good _ rel tour (univ.map inc) (by simpa using cq) dc
  obtain ⟨a,_,eq⟩ := mem_map.mp hg
  let val : {x // x ∈ D} ↪ U := ⟨Subtype.val,Subtype.val_injective⟩
  let lab := (Fintype.equivFinOfCardEq ((Fintype.card_coe L).trans cl)).symm
  let leaves : Fin t ↪ U := lab.toEmbedding.trans ⟨Subtype.val,Subtype.val_injective⟩
  have member (i : Fin t) : leaves i ∈ L := (lab i).property
  have leafedge (i : Fin t) : H (leaves i) v := (mem _).mp (mem_erase.mp (sub (member i))).2
  refine ⟨w,wm,build wv ne leaves leafedge (fun i => (mem_erase.mp (sub (member i))).1)
    (fun i => ((law _ _).mp (leafedge i)).1) (f.trans val)
    (fun i => ((ok _).mp (f i).property).1) (fun i => ((ok _).mp (f i).property).2.1)
    (fun i j h => by
      change leaves i = (f j).val at h
      exact ((ok _).mp (f j).property).2.2 (h ▸ member i)) ?_ arcs⟩
  change H (f A.root).val v
  rw [root,← eq]
  exact (mem _).mp (mem_erase.mp (mem_sdiff.mp a.property).1).2

noncomputable abbrev branch (r t : ℕ) := bend true (stem (forkShape false) false r) t

theorem tree_order (r t : ℕ) : Fintype.card (HubNodes (branch r t) 4 0) = r+t+14 := by
  simp [HubNodes,branch,bend,extend,stem_count,forkShape]; omega

/-- Four incoming leaves at the hub and t additional predecessors at the
interior sink. Both the directed run length and t are free. -/
theorem family {V : Type} [Fintype V] (R : V → V → Prop) (ht : Tournament R)
    (r t : ℕ) (leaf : 1 ≤ t) (room : 2*r+2*t+15 ≤ Fintype.card V) :
    HubCopy R true (branch r t) 4 0 := by
  have body := marked_bend (short_run r) true t (n := 2*(r+4+t+1))
    (by omega) (twice (r+4+t+1) (by omega))
  apply hub R ht true body 4 0 <;> omega

theorem eighteen_in_twentythree {V : Type} [Fintype V] (R : V → V → Prop) (ht : Tournament R)
    (room : 23 ≤ Fintype.card V) : HubCopy R true (branch 3 1) 4 0 :=
  family R ht 3 1 (by decide) room

end SumnerLocal.MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy

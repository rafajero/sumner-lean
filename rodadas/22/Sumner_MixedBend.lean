import Sumner_MixedScore

namespace SumnerLocal.MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed
open Finset Graft

/-- With H = orient R d, the old root and w both point to v.
The two sets of new leaves point into v and out of v, respectively. -/
noncomputable def shape (d : Bool) (A : Shape) (t u : ℕ) : Shape :=
  let B := extend d A
  ⟨(Fin t ⊕ Fin u) ⊕ B.Nodes,inferInstance,.inr B.root,fun i j =>
    (∃ x y, i = .inr x ∧ j = .inr y ∧ B.arc x y) ∨
    (∃ a : Fin t, orient (fun x y => x = .inl (.inl a) ∧ y = .inr (.inl true)) d i j) ∨
    (∃ a : Fin u, orient (fun x y => x = .inr (.inl true) ∧ y = .inl (.inr a)) d i j)⟩

/-- After fixing w and v, select both sets of leaves before embedding the
old rooted pattern. The old root has at least m unused marked positions. -/
theorem at_centre {A : Shape} {m N : ℕ} (good : Guaranteed (Copy A) m N)
    {V : Type} [Fintype V] (R : V → V → Prop) (ht : Tournament R) (d : Bool) (t u : ℕ)
    {w v : V} (wv : orient R d w v) (hi : m+t+1 ≤ (nb (rev (orient R d)) v).card)
    (ho : u ≤ (nb (orient R d) v).card) (room : N+t+u+2 ≤ Fintype.card V) :
    Copy (shape d A t u) V R w := by
  classical
  let H := orient R d
  have law : Tournament H := orient_law ht d
  have ne := ((law _ _).mp wv).1
  let P := nb (rev H) v
  have pw : w ∈ P := (mem_nb _ _ _).mpr wv
  have roomP : m+t ≤ (P.erase w).card := by rw [card_erase_of_mem pw]; change m+t+1 ≤ P.card at hi; omega
  obtain ⟨I,isub,ci⟩ := le_card_iff_exists_subset_card.mp (show t ≤ (P.erase w).card by omega)
  obtain ⟨O,osub,co⟩ := le_card_iff_exists_subset_card.mp ho
  have ie {z : V} (hz : z ∈ I) : H z v := (mem_nb (rev H) v _).mp (mem_erase.mp (isub hz)).2
  have oe {z : V} (hz : z ∈ O) : H v z := (mem_nb _ _ _).mp (osub hz)
  let Q := P.erase w \ I
  have cq : m ≤ Q.card := by rw [show Q = _ from rfl,card_sdiff isub,ci]; omega
  let D := (insert w (insert v (I ∪ O)))ᶜ
  have ok (z : V) : z ∈ D ↔ z ≠ w ∧ z ≠ v ∧ z ∉ I ∧ z ∉ O := by simp [D,not_or]
  have sub : Q ⊆ D := by
    intro z hz
    obtain ⟨zp,zi⟩ := mem_sdiff.mp hz; obtain ⟨zw,zp⟩ := mem_erase.mp zp
    have arc : H z v := (mem_nb (rev H) v _).mp zp
    exact (ok z).mpr ⟨zw,((law _ _).mp arc).1,zi,fun zo => ((law _ _).mp arc).2 (oe zo)⟩
  have dc : N ≤ D.card := by
    rw [show D = _ from rfl,card_compl]
    have := card_insert_le w (insert v (I ∪ O)); have := card_insert_le v (I ∪ O)
    have := card_union_le I O; omega
  let rel (x y : {z // z ∈ D}) := R x.val y.val
  obtain ⟨g,gm,f,root,arcs⟩ := good _ rel (induced ht D) (restrictMarks D Q)
    (by rw [card_restrict,inter_eq_right.mpr sub]; exact cq) (by simpa using dc)
  have qg : g.val ∈ Q := (mem_filter.mp gm).2
  have gv : H (f A.root).val v := by
    rw [root]; exact (mem_nb (rev H) v _).mp (mem_erase.mp (mem_sdiff.mp qg).1).2
  let il := (Fintype.equivFinOfCardEq ((Fintype.card_coe I).trans ci)).symm
  let ol := (Fintype.equivFinOfCardEq ((Fintype.card_coe O).trans co)).symm
  let iMap : Fin t ↪ V := il.toEmbedding.trans ⟨Subtype.val,Subtype.val_injective⟩
  let oMap : Fin u ↪ V := ol.toEmbedding.trans ⟨Subtype.val,Subtype.val_injective⟩
  have im (i : Fin t) : iMap i ∈ I := (il i).property
  have om (j : Fin u) : oMap j ∈ O := (ol j).property
  let leaves := combine iMap oMap (by
    intro i j eq
    exact ((law _ _).mp (ie (im i))).2 (eq.symm ▸ oe (om j)))
  let head : Bool ↪ V := ⟨fun b => if b then v else w,by
    intro b c hh; cases b <;> cases c <;> simp_all⟩
  let val : {z // z ∈ D} ↪ V := ⟨Subtype.val,Subtype.val_injective⟩
  let body := combine head (f.trans val) (by
    intro b j; cases b
    · exact ((ok _).mp (f j).property).1.symm
    · exact ((ok _).mp (f j).property).2.1.symm)
  let emb := combine leaves body (by
    intro p j
    cases j with
    | inr j =>
      cases p with
      | inl i =>
        intro eq; change iMap i = (f j).val at eq
        exact ((ok _).mp (f j).property).2.2.1 (eq ▸ im i)
      | inr i =>
        intro eq; change oMap i = (f j).val at eq
        exact ((ok _).mp (f j).property).2.2.2 (eq ▸ om i)
    | inl b =>
      cases p with
      | inl i => cases b
                 · exact (mem_erase.mp (isub (im i))).1
                 · exact ((law _ _).mp (ie (im i))).1
      | inr i => cases b
                 · intro eq; change oMap i = w at eq
                   exact ((law _ _).mp wv).2 (eq ▸ oe (om i))
                 · exact ((law _ _).mp (oe (om i))).1.symm)
  refine ⟨emb,rfl,?_⟩
  intro i j h
  rcases h with ⟨x,y,rfl,rfl,xy⟩ | ⟨a,ha⟩ | ⟨a,ha⟩
  · rcases xy with ⟨x,y,rfl,rfl,xy⟩ | xy
    · exact arcs x y xy
    · cases d <;> rcases xy with ⟨rfl|rfl,rfl⟩ <;> first | exact wv | exact gv
  · cases d <;> obtain ⟨e1,e2⟩ := ha <;> rw [e1,e2] <;> exact ie (im a)
  · cases d <;> obtain ⟨e1,e2⟩ := ha <;> rw [e1,e2] <;> exact oe (om a)

/-- Marked copy with arbitrary incoming and outgoing leaf counts. -/
theorem marked {A : Shape} {m N n s K : ℕ} (good : Guaranteed (Copy A) m N)
    (d : Bool) (t u : ℕ) (test : ScoreTest n s (m+t+1))
    (reserve : N+t+u+2 ≤ K) (degree : n+(2*u-1) ≤ K) :
    Guaranteed (Copy (shape d A t u)) (s+(2*u-1)) K := by
  classical
  intro V _ R ht M hm room
  obtain ⟨w,wm,v,wv,hi,ho⟩ := two_sided (orient R d) (orient_law ht d) M u (by omega) test hm (degree.trans room)
  exact ⟨w,wm,at_centre good R ht d t u wv hi ho (reserve.trans room)⟩

noncomputable abbrev branch (r t u : ℕ) := shape true (stem (forkShape false) false r) t u

theorem order (r t u : ℕ) : Fintype.card (HubNodes (branch r t u) 4 0) = r+t+u+14 := by
  simp [HubNodes,branch,shape,extend,stem_count,forkShape]; omega

theorem one_out {V : Type} [Fintype V] (R : V → V → Prop) (ht : Tournament R)
    (r t : ℕ) (enough : 2 ≤ r+t) (incoming : 1 ≤ t)
    (room : 2*r+2*t+16 ≤ Fintype.card V) : HubCopy R true (branch r t 1) 4 0 := by
  have body := marked (short_run r) true t 1 (fewer (r+4+t+1) (by omega))
    (K := 2*r+2*t+11) (by omega) (by omega)
  apply hub R ht true body 4 0 <;> omega

theorem nineteen_in_twentyfour {V : Type} [Fintype V] (R : V → V → Prop) (ht : Tournament R)
    (room : 24 ≤ Fintype.card V) : HubCopy R true (branch 3 1 1) 4 0 :=
  one_out R ht 3 1 (by decide) (by decide) room

end SumnerLocal.MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed

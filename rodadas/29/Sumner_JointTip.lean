import Sumner_ThreeArms
import Batteries.Tactic.OpenPrivate

namespace SumnerLocal.MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed.Bridge.Blocks
open Finset Graft
open private assemble from Sumner_MarkedBlocks

/-- If a single marked vertex can play either role, only one common-root budget
per block is needed to mark both endpoints simultaneously. -/
theorem both_from_joint {V : Type} [Fintype V] {A B : Shape} {k n : ℕ}
    (joint : Guaranteed (fun U _ R z => Copy A U R z ∧ Copy B U R z) k n)
    (fit : k ≤ n) (R : V → V → Prop) (ht : Tournament R) (d : Bool) (M : Finset V)
    (marks : 2*k ≤ M.card) (room : 2*n ≤ Fintype.card V) : Both R A B d M := by
  classical
  obtain ⟨D,cd,ce,md,me⟩ := split_marks M fit marks room
  have pick (E : Finset V) (space : n ≤ E.card) (enough : k ≤ (E ∩ M).card) :
      ∃ z : {v // v ∈ E}, z.val ∈ M ∧
        Copy A _ (fun i j => R i.val j.val) z ∧ Copy B _ (fun i j => R i.val j.val) z := by
    obtain ⟨z,zm,az,bz⟩ := joint _ _ (induced ht E) (restrictMarks E M)
      (by rw [card_restrict]; omega) (by rw [Fintype.card_coe]; omega)
    exact ⟨z,(mem_filter.mp zm).2,az,bz⟩
  obtain ⟨x,xm,ax,bx⟩ := pick D cd md
  obtain ⟨y,ym,ay,by'⟩ := pick Dᶜ ce me
  have sep : Disjoint D Dᶜ := disjoint_compl_right
  have neq : y.val ≠ x.val := fun eq => (mem_compl.mp y.property) (eq ▸ x.property)
  by_cases edge : orient R d x.val y.val
  · exact assemble sep xm ym ax by' edge
  · exact assemble sep.symm ym xm ay bx ((orient_law ht d _ _).mpr ⟨neq,edge⟩)

end SumnerLocal.MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed.Bridge.Blocks

namespace SumnerLocal.MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed.SecondSite.Interior
open private reserved from Sumner_WindowGrowth

/-- Fill the side star while reserving an explicitly prescribed list for a tail. -/
theorem reserve_window {k : ℕ} (W : Window k) {V : Type} [Fintype V]
    (R : V → V → Prop) (ht : Tournament R) (e : Fin (k+3) ↪ V) (L : List V)
    (sk : Fits W R e) (yp : R (e 1) (e 0)) (apart : ∀ i, e i ∉ L)
    (many : L.length+k+6 ≤ (nb R (e 0)).card) :
    ∃ f : (branch W).Nodes ↪ V, f (branch W).root = e W.tip ∧
      (∀ i j, (branch W).arc i j → R (f i) (f j)) ∧ ∀ i, f i ∉ L :=
  reserved W R ht e L sk yp apart many

end SumnerLocal.MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed.SecondSite.Interior

namespace SumnerLocal.MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed.SecondSite.Paired
open Finset Graft Bridge.Blocks Interior
variable {V : Type} [Fintype V]

/-- The two orientations of the private leaf share the same marked tip. -/
theorem common_high (R : V → V → Prop) (ht : Tournament R) {b t : V} (bt : R b t)
    (hi : 6 ≤ (nb (rev R) b).card) (ho : 2 ≤ (nb R b).card)
    (room : 16 ≤ Fintype.card V) (o : Bool) : Copy (model (shortArm o)) V R t := by
  cases o with
  | false => exact Long.high 1 V R ht b t bt hi room
  | true => exact OutLeaf.high R ht bt (by omega) ho (by omega)

/-- An incoming frame permits both choices of the private edge when its two
junctions have enough out-neighbors; the tip stays at position five. -/
theorem common_low (R : V → V → Prop) (ht : Tournament R) (e : Fin 7 ↪ V)
    (sk : Skeleton R e) (yp : R (e 1) (e 0)) (pRich : 10 ≤ (nb R (e 0)).card)
    (bRich : 8 ≤ (nb R (e 4)).card) (o : Bool) : Copy (model (shortArm o)) V R (e 5) := by
  classical
  obtain ⟨pg,yg,gu,ub,bt,xb⟩ := sk
  cases o with
  | false =>
    have walk : Long.Walk 1 R e := by
      refine ⟨pg,yg,?_,xb⟩
      intro j
      have cases3 : ∀ i : Fin 3, i=0 ∨ i=1 ∨ i=2 := by decide
      rcases cases3 j with h|h|h <;> rw [h] <;> assumption
    obtain ⟨f,rt,ar,_⟩ := reserve_window (Long.family 1) R ht e [] (Long.fits_iff.mpr walk)
      yp (by simp) pRich
    exact ⟨f,rt,ar⟩
  | true =>
    let U := univ.image e
    have count : U.card ≤ 7 := card_image_le.trans_eq (by simp)
    have rem := card_sdiff_add_card_inter (nb R (e 4)) U
    have cap := card_le_card (inter_subset_right (nb R (e 4)) U)
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (nb R (e 4) \ U).card by omega)
    have bx := (mem_nb R (e 4) x).mp (mem_sdiff.mp hx).1
    have free (i) : e i ≠ x := fun eq => (mem_sdiff.mp hx).2 (mem_image.mpr ⟨i,mem_univ _,eq⟩)
    let f := e.trans (Equiv.swap (e 6) x).toEmbedding
    have fix (i : Fin 7) (h : i ≠ 6) : f i = e i :=
      Equiv.swap_apply_of_ne_of_ne (fun eq => h (e.injective eq)) (free i)
    have atSix : f 6 = x := Equiv.swap_apply_left _ _
    have z₀ := fix 0 (by decide); have z₁ := fix 1 (by decide)
    have z₂ := fix 2 (by decide); have z₃ := fix 3 (by decide)
    have z₄ := fix 4 (by decide); have z₅ := fix 5 (by decide)
    rw [← z₅]
    apply OutLeaf.fill_frame R ht f _ (by simpa only [z₀,z₁] using yp) _
    · unfold OutLeaf.Frame
      simpa only [z₀,z₁,z₂,z₃,z₄,z₅,atSix] using And.intro pg ⟨yg,gu,ub,bt,bx⟩
    · rw [z₀]; omega

/-- A seven-mark joint guarantee in a block of eighteen vertices. -/
theorem short_joint : Guaranteed (fun U _ R z => ∀ o, Copy (model (shortArm o)) U R z) 7 18 := by
  classical
  intro U _ R ht M hm hn
  by_cases found : ∃ b t, t ∈ M ∧ R b t ∧ 6 ≤ (nb (rev R) b).card ∧ 2 ≤ (nb R b).card
  · obtain ⟨b,t,tm,bt,hi,ho⟩ := found
    exact ⟨t,tm,common_high R ht bt hi ho (by omega)⟩
  have rich {p g : U} (pm : p ∈ M) (gm : g ∈ M) (pg : R p g) : 12 ≤ (nb R p).card := by
    have balance := RootDegrees.degree_total R ht p
    have two : 2 ≤ (nb R p).card := by
      by_contra few
      let P := nb (rev R) p
      have n : 16 ≤ P.card := by change 16 ≤ (nb (rev R) p).card; omega
      obtain ⟨b,bP,hi,ho⟩ := degrees_on R ht P 6 2 (by omega)
      have lift (E : U → U → Prop) : P.filter (fun v => E b v) ⊆ nb E b :=
        fun v h => (mem_nb E b v).mpr (mem_filter.mp h).2
      exact found ⟨b,p,pm,(mem_nb (rev R) p b).mp bP,hi.trans (card_le_card (lift (rev R))),
        ho.trans (card_le_card (lift R))⟩
    have small : ¬ 6 ≤ (nb (rev R) p).card := fun h => found ⟨p,g,gm,pg,h,two⟩
    omega
  obtain ⟨e,em,sk,yp⟩ := seven R ht M hm
  have p := rich (em 0) (em 2) sk.1
  have b := rich (em 4) (em 5) sk.2.2.2.2.1
  exact ⟨e 5,em 5,common_low R ht e sk yp (by omega) (by omega)⟩

theorem short_pair_joint (a b d s : Bool) : Guaranteed (Copy (shortPair a b d s)) 14 36 := by
  intro U _ R ht M hm hn
  apply fixed_endpoint (both_from_joint (k:=7) (n:=18) ?_ (by decide) R ht d M hm hn) s
  intro W _ S hs P hp hw
  obtain ⟨z,zm,cp⟩ := short_joint W S hs P hp hw
  exact ⟨z,zm,cp a,cp b⟩

/-- All 64 labelled variants at order 52, in particular at 57. -/
theorem thirtythree_in_fiftytwo (a b c i s o : Bool) (R : V → V → Prop) (ht : Tournament R)
    (room : 52 ≤ Fintype.card V) : ∃ z, Copy (triple (shortArm c) a b i s o) V R z := by
  apply Bridge.forget_mark (M:=univ)
  apply Bridge.marked_bridge (short_guarantee c) (short_pair_joint a b i s) R ht o
  · simp only [card_univ]; omega
  all_goals simp only [arm_order,short_pair_order,short_extra]; omega

theorem thirtythree_in_fiftyseven (a b c i s o : Bool) (R : V → V → Prop) (ht : Tournament R)
    (room : 57 ≤ Fintype.card V) : ∃ z, Copy (triple (shortArm c) a b i s o) V R z :=
  thirtythree_in_fiftytwo a b c i s o R ht (by omega)

end SumnerLocal.MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed.SecondSite.Paired

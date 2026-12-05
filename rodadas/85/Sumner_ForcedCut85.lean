import Sumner_LeafHall
import Sumner_PureLeafTransfer
import Mathlib.Data.Finset.Powerset

namespace SumnerLocal.ThreeArmBounds.Pivot.Round85.LastLeaf
open Finset MixedBrooms SinkExtension Attachment.Graft MixedBrooms.Attachment.Turn.Labels
open scoped Classical
variable {X V : Type} [Fintype X] [Fintype V]

/-- X consists of all vertices except the missing leaf, including every other leaf. -/
def Rooted (D : X → X → Prop) (R : V → V → Prop) (p : X) (v : V) (f : X ↪ V) : Prop :=
  f p=v ∧ ∀ i j, D i j → R (f i) (f j)

/-- Positions occupied by every pruned embedding with the specified parent image. -/
def Forced (D : X → X → Prop) (R : V → V → Prop) (p : X) (v x : V) : Prop :=
  ∀ f : X ↪ V, Rooted D R p v f → x ∈ univ.map f

noncomputable def parents (D : X → X → Prop) (R : V → V → Prop) (p : X) : Finset V :=
  univ.filter (fun v => ∃ f, Rooted D R p v f)

/-- The remaining tree may be re-embedded in its entirety before attaching the last leaf. -/
theorem completion_iff (D : X → X → Prop) (R : V → V → Prop) (p : X) (b : Bool) :
    Embeds (LeafTransfer.Add D p b 1) R ↔
      ∃ v x, orient R b v x ∧ ¬Forced D R p v x := by
  classical
  constructor
  · rintro ⟨g,ok⟩
    let f : X ↪ V := Function.Embedding.inl.trans g
    let x := g (.inr (0 : Fin 1))
    have base : Rooted D R p (f p) f := ⟨rfl,fun i j h => ok (.inl i) (.inl j) h⟩
    refine ⟨f p,x,?_,?_⟩
    · cases b
      · exact ok (.inr 0) (.inl p) ⟨rfl,rfl⟩
      · exact ok (.inl p) (.inr 0) ⟨rfl,rfl⟩
    · intro all
      obtain ⟨i,_,hit⟩ := mem_map.mp (all f base)
      exact Sum.noConfusion (g.injective (show g (.inl i)=g (.inr 0) from hit))
  · rintro ⟨v,x,arrow,lacks⟩
    obtain ⟨f,base,unused⟩ : ∃ f, Rooted D R p v f ∧ x∉univ.map f := by
      by_contra h
      apply lacks
      intro f root
      by_contra unused
      exact h ⟨f,root,unused⟩
    let leaf : Fin 1 ↪ V := ⟨fun _ => x,fun _ _ _ => Subsingleton.elim _ _⟩
    let g := combine f leaf (fun i _ eq => unused (mem_map.mpr ⟨i,mem_univ i,eq⟩))
    have a : orient R b (f p) x := base.1.symm ▸ arrow
    refine ⟨g,?_⟩
    rintro (i|i) (j|j) h
    · exact base.2 i j h
    · obtain ⟨rfl,rfl⟩ := h; exact a
    · obtain ⟨rfl,rfl⟩ := h; exact a
    · exact h.elim

/-- Positions pointing the wrong way for the leaf, measured at its parent. -/
noncomputable def opposite (R : V → V → Prop) (b : Bool) (v : V) : Finset V :=
  univ.filter (fun x => orient R b x v)

/-- Every free position points the wrong way in the absence of a completion. -/
theorem free_subset_opposite {D : X → X → Prop} {R : V → V → Prop} {p : X} {b : Bool}
    {v : V} {f : X ↪ V} (tour : Tournament R)
    (no : ¬ Embeds (LeafTransfer.Add D p b 1) R) (base : Rooted D R p v f) :
    LeafHall.free f ⊆ opposite R b v := by
  classical
  intro x hx
  have fresh := (LeafHall.mem_free f x).mp hx
  have distinct : x≠v := fun e => fresh p (base.1.trans e.symm)
  apply mem_filter.mpr
  refine ⟨mem_univ x,((orient_law tour b) x v).mpr ⟨distinct,?_⟩⟩
  intro arc
  apply no ((completion_iff D R p b).mpr ⟨v,x,arc,?_⟩)
  intro force
  exact (mem_compl.mp hx) (force f base)

/-- At the boundary degree, even two different free sets at one parent force a gain. -/
theorem gain_of_two_images {D : X → X → Prop} {R : V → V → Prop} {p : X} {b : Bool}
    {v : V} {f g : X ↪ V} (tour : Tournament R)
    (froot : Rooted D R p v f) (groot : Rooted D R p v g)
    (deg : (opposite R b v).card ≤ Fintype.card V-Fintype.card X)
    (different : LeafHall.free f ≠ LeafHall.free g) : Embeds (LeafTransfer.Add D p b 1) R := by
  classical
  by_contra no
  have eq (k : X ↪ V) (root : Rooted D R p v k) : LeafHall.free k=opposite R b v := by
    apply eq_of_subset_of_card_le (free_subset_opposite tour no root)
    simpa [LeafHall.free,card_compl] using deg
  exact different ((eq f froot).trans (eq g groot).symm)

/-- The initial copy and any number of other pruned copies may be used separately.
A new free position need not be released at the same time as the other positions. -/
theorem gain_of_releases {D : X → X → Prop} {R : V → V → Prop} {p : X} {b : Bool}
    {v : V} {f : X ↪ V} (tour : Tournament R) (base : Rooted D R p v f) (J : Finset V)
    (initiallyUsed : Disjoint J (LeafHall.free f))
    (release : ∀ x∈J, ∃ g : X ↪ V, Rooted D R p v g ∧ x∈LeafHall.free g)
    (enough : (opposite R b v).card < (Fintype.card V-Fintype.card X)+J.card) :
    Embeds (LeafTransfer.Add D p b 1) R := by
  classical
  by_contra no
  have sub : J∪LeafHall.free f ⊆ opposite R b v := by
    apply union_subset
    · intro x hx
      obtain ⟨g,root,hg⟩ := release x hx
      exact free_subset_opposite tour no root hg
    · exact free_subset_opposite tour no base
  have count := card_le_card sub
  rw [card_union_of_disjoint initiallyUsed] at count
  simp only [LeafHall.free,card_compl,card_map,card_univ] at count
  omega

noncomputable def freeSets (D : X → X → Prop) (R : V → V → Prop) (p : X) (v : V) :
    Finset (Finset V) := univ.filter (fun A => ∃ f, Rooted D R p v f ∧ A=LeafHall.free f)

/-- A quantitative bound on how many distinct images a blocked parent can support. -/
theorem diversity_bound {D : X → X → Prop} {R : V → V → Prop} {p : X} {b : Bool}
    (tour : Tournament R) (no : ¬ Embeds (LeafTransfer.Add D p b 1) R) (v : V) :
    (freeSets D R p v).card ≤ (opposite R b v).card.choose (Fintype.card V-Fintype.card X) := by
  classical
  rw [← card_powersetCard]
  apply card_le_card
  intro A hA
  obtain ⟨f,base,rfl⟩ := (mem_filter.mp hA).2
  exact mem_powersetCard.mpr ⟨free_subset_opposite tour no base,by simp [LeafHall.free,card_compl]⟩

variable [DecidableEq V]

/-- Exactly the directed cut clause of the residual H3. -/
def Robust (R : V → V → Prop) : Prop :=
  ∀ S U : Finset V, S.card≤1 → Disjoint S U → U.Nonempty → S∪U≠univ →
    ∃ u∈U, ∃ v, v∉S ∧ v∉U ∧ R v u

theorem robust_reverse {R : V → V → Prop} (cut : Robust R) : Robust (fun i j => R j i) := by
  classical
  intro S U small dis live proper
  let W := (S∪U)ᶜ
  have extW : W.Nonempty := by
    by_contra! e
    apply proper
    apply eq_univ_of_forall
    intro x
    by_contra h
    exact e ⟨x,mem_compl.mpr h⟩
  have sw : Disjoint S W := disjoint_left.mpr (fun x hx hw => (mem_compl.mp hw) (mem_union_left _ hx))
  have properW : S∪W≠univ := by
    obtain ⟨x,hx⟩ := live
    intro eq
    rcases mem_union.mp (eq.symm ▸ mem_univ x : x∈S∪W) with a|a
    · exact disjoint_left.mp dis a hx
    · exact (mem_compl.mp a) (mem_union_right _ hx)
  obtain ⟨x,hx,y,ys,yw,arc⟩ := cut S W small sw extW properW
  have yu : y∈U := by
    by_contra h
    exact yw (mem_compl.mpr (fun a => (mem_union.mp a).elim ys h))
  exact ⟨y,yu,x,fun a => (mem_compl.mp hx) (mem_union_left _ a),
    fun a => (mem_compl.mp hx) (mem_union_right _ a),arc⟩

/-- Among two exhibited embeddings for each parent in P, a candidate vertex common
to both images must be in the cut or its one exceptional site. -/
theorem gain_of_overlap_cut {D : X → X → Prop} {R : V → V → Prop} {p : X} (b : Bool)
    (cut : Robust R) (S P : Finset V) (small : S.card≤1) (dis : Disjoint S P)
    (live : P.Nonempty) (proper : S∪P≠univ)
    (overlap : ∀ u∈P, ∃ f g : X ↪ V, Rooted D R p u f ∧ Rooted D R p u g ∧
      ∀ x∈univ.map f ∩ univ.map g, orient R b u x → x∈S∪P) :
    Embeds (LeafTransfer.Add D p b 1) R := by
  classical
  have oriented : Robust (fun i j => orient R b j i) := by
    cases b
    · exact cut
    · exact robust_reverse cut
  obtain ⟨u,hu,x,hS,hP,arc⟩ := oriented S P small dis live proper
  obtain ⟨f,g,hf,hg,common⟩ := overlap u hu
  apply (completion_iff D R p b).mpr
  refine ⟨u,x,arc,?_⟩
  intro forced
  exact (mem_union.mp (common x (mem_inter.mpr ⟨forced f hf,forced g hg⟩) arc)).elim hS hP

/-- Two entering arcs with four distinct endpoints when each side has at least two vertices. -/
theorem disjoint_entries {R : V → V → Prop} (cut : Robust R) (P : Finset V)
    (inside : 1<P.card) (outside : 1<Pᶜ.card) :
    ∃ u∈P, ∃ x∉P, ∃ v∈P, ∃ y∉P, u≠v ∧ x≠y ∧ R x u ∧ R y v := by
  classical
  have avoiding (a : V) : ∃ u∈P, ∃ x∉P, u≠a ∧ x≠a ∧ R x u := by
    obtain ⟨i,hi,ia⟩ := exists_mem_ne inside a
    obtain ⟨j,hj,ja⟩ := exists_mem_ne outside a
    have dis : Disjoint {a} (P.erase a) := disjoint_singleton_left.mpr (not_mem_erase _ _)
    have proper : {a}∪P.erase a≠univ := by
      intro eq
      rcases mem_union.mp (eq.symm ▸ mem_univ j : j∈{a}∪P.erase a) with h|h
      · exact ja (mem_singleton.mp h)
      · exact (mem_compl.mp hj) (mem_of_mem_erase h)
    obtain ⟨u,hu,x,ha,hx,arc⟩ := cut {a} (P.erase a) (by simp) dis
      ⟨i,mem_erase.mpr ⟨ia,hi⟩⟩ proper
    have xa : x≠a := fun h => ha (mem_singleton.mpr h)
    exact ⟨u,mem_of_mem_erase hu,x,fun h => hx (mem_erase.mpr ⟨xa,h⟩),(mem_erase.mp hu).1,xa,arc⟩
  obtain ⟨a,_,_,_,_⟩ := one_lt_card.mp inside
  obtain ⟨u,hu,x,hx,_,_,first⟩ := avoiding a
  obtain ⟨v,hv,y,hy,vu,_,second⟩ := avoiding u
  by_cases xy : x=y
  · subst y
    obtain ⟨w,hw,z,hz,_,zx,third⟩ := avoiding x
    by_cases uw : u=w
    · subst w; exact ⟨v,hv,x,hx,u,hu,z,hz,vu,zx.symm,second,third⟩
    · exact ⟨u,hu,x,hx,w,hw,z,hz,uw,zx.symm,first,third⟩
  · exact ⟨u,hu,x,hx,v,hv,y,hy,vu.symm,xy,first,second⟩

/-- Either the leaf fits after re-embedding, or two outside vertices are forced,
each in every pruned copy with the corresponding attainable parent. -/
theorem forced_cut {D : X → X → Prop} {R : V → V → Prop} {p : X} (b : Bool)
    (cut : Robust R) (P : Finset V) (attained : P ⊆ parents D R p)
    (inside : 1<P.card) (outside : 1<Pᶜ.card) :
    Embeds (LeafTransfer.Add D p b 1) R ∨
    ∃ u∈P, ∃ x∉P, ∃ v∈P, ∃ y∉P, u≠v ∧ x≠y ∧
      (∃ f, Rooted D R p u f) ∧ (∃ g, Rooted D R p v g) ∧
      orient R b u x ∧ orient R b v y ∧ Forced D R p u x ∧ Forced D R p v y := by
  classical
  by_cases done : Embeds (LeafTransfer.Add D p b 1) R
  · exact Or.inl done
  have oriented : Robust (fun i j => orient R b j i) := by
    cases b
    · exact cut
    · exact robust_reverse cut
  obtain ⟨u,hu,x,hx,v,hv,y,hy,uv,xy,first,second⟩ := disjoint_entries oriented P inside outside
  have fixed (v x : V) (arc : orient R b v x) : Forced D R p v x := by
    by_contra available
    exact done ((completion_iff D R p b).mpr ⟨v,x,arc,available⟩)
  exact Or.inr ⟨u,hu,x,hx,v,hv,y,hy,uv,xy,(mem_filter.mp (attained hu)).2,
    (mem_filter.mp (attained hv)).2, first,second,fixed u x first,fixed v y second⟩

end SumnerLocal.ThreeArmBounds.Pivot.Round85.LastLeaf

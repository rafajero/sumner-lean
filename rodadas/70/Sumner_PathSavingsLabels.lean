import Sumner_RegularPath
import Sumner_PathGrowth

namespace SumnerLocal.ThreeArmBounds.Pivot.FourVertexPath
open MixedBrooms SinkExtension Attachment.Graft ForkSavings
open MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed

private def separate (r : ℕ) : Fin (r+1) ↪ Option (Fin r) where
  toFun := Fin.cases none some
  inj' := by intro j k; cases j using Fin.cases <;> cases k using Fin.cases <;> simp

private def group {W : Type} (r t : ℕ) (q : Equiv.Perm (Fin 4)) :
    ((Option W ⊕ Fin 3) ⊕ Fin t) ⊕ Option (Fin r) ↪
      (Fin 4 ⊕ Fin r) ⊕ ((W ⊕ Fin t) ⊕ Unit) where
  toFun
    | .inl (.inl (.inl none)) => .inr (.inr ())
    | .inl (.inl (.inl (some w))) => .inr (.inl (.inl w))
    | .inl (.inl (.inr j)) => .inl (.inl (q.symm j.castSucc))
    | .inl (.inr j) => .inr (.inl (.inr j))
    | .inr none => .inl (.inl (q.symm (Fin.last 3)))
    | .inr (some j) => .inl (.inr j)
  inj' := by
    rintro (((( _|u)|i)|j)|(_|k)) (((( _|z)|m)|n)|(_|s)) h <;> simp_all
    all_goals first | exact (Fin.castSucc_lt_last _).ne h | exact (Fin.castSucc_lt_last _).ne h.symm

private def coordinates {X W : Type} (i : X ↪ Option W ⊕ Fin 3) (q : Equiv.Perm (Fin 4))
    (r t : ℕ) : ((X ⊕ Fin t) ⊕ Fin (r+1)) ↪ (Fin 4 ⊕ Fin r) ⊕ ((W ⊕ Fin t) ⊕ Unit) :=
  (Function.Embedding.sumMap (Function.Embedding.sumMap i (.refl (Fin t))) (separate r)).trans (group r t q)

private theorem normal {X W : Type} {D : X → X → Prop} {F : W → W → Prop} {x : W} {p : X}
    (i : X ↪ Option W ⊕ Fin 3) (l : Fin 3 ↪ X) (hp : i p=.inl none) (hl : ∀ j,i (l j)=.inr j)
    (arc : ∀ u v,D u v → LeafTransfer.Add (PendantPivot.Trunk F {x}) none false 3 (i u) (i v))
    (q : Equiv.Perm (Fin 4)) (root : Fin 4) (word : Word) (r t M : ℕ)
    (bound : Universal (BranchJoin.Family (Path word) root F x r t) M) :
    Universal (GrowthPath D p true l q root word r t) M := by
  classical
  let e := coordinates i q r t
  let mark := q.toEmbedding.trans (four l r t)
  have onMark (j : Fin 4) : e (mark j)=.inl (.inl j) := by
    have marked (k : Fin 4) : e (four l r t k)=.inl (.inl (q.symm k)) := by
      cases k using Fin.lastCases
      all_goals simp [e,coordinates,group,separate,four,old,hl]
    simpa [mark] using marked (q j)
  have at_p : e (old r t p)=.inr (.inr ()) := by simp [e,old,coordinates,group,hp]
  have avoid {v : X} (off : old r t v ∉ Set.range mark) {j : Fin 3} (hit : i v=.inr j) : False := by
    have same : v=l j := i.injective (hit.trans (hl j).symm)
    apply off
    exact ⟨q.symm j.castSucc,by simp [mark,four,old,same]⟩
  have new_mark : (Sum.inr 0 : (X ⊕ Fin t) ⊕ Fin (r+1)) ∈ Set.range mark :=
    ⟨q.symm (Fin.last 3),by simp [mark,four]⟩
  intro V _ R ht size
  apply ForestBudget.transport (D:=GrowthPath D p true l q root word r t)
    (E:=BranchJoin.Family (Path word) root F x r t) e _ (by exact @bound) R ht size
  intro u v edge
  change Replace (PendantPivot.Growth D p true (r+1) t) (old r t p) false mark root (Path word) u v at edge
  rcases edge with ⟨uv,ou,ov⟩|bridge|⟨a,b,rfl,rfl,ab⟩
  · rcases u with (u|u)|u <;> rcases v with (v|v)|v
    all_goals try exact uv.elim
    · have h := arc u v uv
      generalize hu : i u=ku at h
      generalize hv : i v=kv at h
      rcases ku with (_|u')|j <;> rcases kv with (_|v')|k
      all_goals first | exact (avoid ou hu).elim | exact (avoid ov hv).elim | exact h.elim |
        exact (Option.noConfusion h.1) | simpa [e,coordinates,group,hu,hv,BranchJoin.Family,
          BranchJoin.Arc,BranchJoin.Padded,ForestBudget.Split,BranchJoin.roots,LeafTransfer.Add,PendantPivot.Trunk] using h
    · obtain ⟨rfl,_⟩ := uv
      simp [e,coordinates,group,hp,BranchJoin.Family,BranchJoin.Arc,BranchJoin.roots]
    · exact Bool.noConfusion uv.2
    · exact Bool.noConfusion uv.2
    · exact Bool.noConfusion uv.2
    · have h : Sum.inl v=Sum.inl p := uv.1
      cases Sum.inl.inj h
      cases u using Fin.cases with
      | zero => exact (ou new_mark).elim
      | succ j => simp [e,coordinates,separate,group,hp,BranchJoin.Family,BranchJoin.Arc,BranchJoin.roots]
    · exact Sum.noConfusion uv.1
  · obtain ⟨rfl,rfl⟩ := bridge
    rw [onMark,at_p]; rfl
  · rw [onMark,onMark]; exact ab

private def flip (word : Word) : Word := (!word.1,!word.2.1,!word.2.2)

private theorem reverse_path {X : Type} (D : X → X → Prop) (p : X) (l : Fin 3 ↪ X)
    (q : Equiv.Perm (Fin 4)) (root : Fin 4) (word : Word) (r t : ℕ) (u v)
    (e : GrowthPath D p false l q root word r t u v) :
    GrowthPath (rev D) p true l q root (flip word) r t v u := by
  rcases e with ⟨uv,ou,ov⟩|bridge|⟨a,b,rfl,rfl,ab⟩
  · refine Or.inl ⟨?_,ov,ou⟩
    rcases u with (u|u)|u <;> rcases v with (v|v)|v <;>
      simp_all [PendantPivot.Growth,LeafTransfer.Add,rev]
  · exact Or.inr (Or.inl ⟨bridge.2,bridge.1⟩)
  · apply Or.inr; apply Or.inr
    refine ⟨b,a,rfl,rfl,?_⟩
    rcases word with ⟨h,j,k⟩
    cases h <;> cases j <;> cases k <;> simp_all [Path,flip] <;> tauto

structure Savings (site : ForkSavings.Site) : Prop where
  bound : ∀ q root word r t, site.improved≤t →
    Universal (GrowthPath (edge site.base) site.pivot site.outgoing site.leaves q root word r t) (28+2*r+2*t)

theorem savingsAt (id : String) (G : Edges 16) (p : Fin 16) (dir : Bool) (l : Fin 3 ↪ Fin 16)
    (F : Edges 12) (x w : Fin 12) (i : Fin 16 ↪ Option (Fin 12) ⊕ Fin 3)
    (hp : i p=.inl none) (hl : ∀ k,i (l k)=.inr k)
    (arcs : ∀ u v,orient (edge G) dir u v →
      LeafTransfer.Add (PendantPivot.Trunk (edge F) {x}) none false 3 (i u) (i v))
    (nx : x≠w) (src : ∀ u, ¬edge F u w) {B C : ℕ}
    (whole : Universal (edge F) B) (cut : Universal (RootSlack.Without (edge F) w) C) :
    Savings (siteFrom id G p dir l F x w i hp hl arcs nx src (by exact @whole) (by exact @cut)) := by
  constructor
  intro q root word r t threshold V _ R ht size
  change max B (C+2)-12≤t at threshold
  have base (s : Word) : Universal (BranchJoin.Family (Path s) root (edge F) x r t) (28+2*r+2*t) := by
    intro U _ S law room
    exact four_saved (edge F) x w nx src root s (by exact @whole) (by exact @cut)
      (by rw [Fintype.card_fin]; omega) (by rw [Fintype.card_fin]; omega)
      (by rw [Fintype.card_fin]; omega) S law (by rw [Fintype.card_fin]; omega)
  cases dir with
  | true => exact normal i l hp hl arcs q root word r t _ (by exact @base word) R ht size
  | false =>
    obtain ⟨f,fa⟩ := normal (D:=rev (edge G)) i l hp hl arcs q root (flip word) r t _
      (by exact @base (flip word)) (rev R) (tournament_reverse ht) size
    exact ⟨f,fun u v uv => fa v u (reverse_path (edge G) p l q root word r t u v uv)⟩

end SumnerLocal.ThreeArmBounds.Pivot.FourVertexPath

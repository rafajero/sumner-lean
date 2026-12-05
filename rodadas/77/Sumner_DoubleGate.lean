import Sumner_IndependentSites

namespace SumnerLocal.ThreeArmBounds.Pivot.LeafHall.Exchange.Forced17
open Finset
set_option maxHeartbeats 16000000
set_option maxRecDepth 16000

/-- Rows are bit sets of out-neighbours. -/
def treeRows : List ℕ := [1536,1,10,16,0,16,160,256,49152,0,0,1,4,64,0,0,256]
def hostRows : List ℕ := [1876,4294967273,330,497,2096838,405,416,4294967045,3600,
  67107948,134215788,268431469,536863085,1073725805,2147451245,4294902125,
  4294836589,4294705517,4294443373,4293919085,4292870509,4290773373,
  4286579069,4278190461,4261413245,4227858813,4160750461,4026533757,
  3758100349,3221233533,2147499901,32637]
def Tree (i j : Fin 17) : Prop := (treeRows.get! i.val).testBit j.val=true
def Host (i j : Fin 32) : Prop := (hostRows.get! i.val).testBit j.val=true
instance : DecidableRel Tree := fun _ _ => inferInstanceAs (Decidable (_=true))
instance : DecidableRel Host := fun _ _ => inferInstanceAs (Decidable (_=true))
def coreLabel (i : Fin 9) : Fin 17 := ⟨i.val,by omega⟩
def start : Fin 9 ↪ Fin 32 := ⟨fun i => ⟨i.val,by omega⟩,fun _ _ h => Fin.ext (congrArg (fun v : Fin 32 => v.val) h)⟩
def restrictCore (h : Fin 17 ↪ Fin 32) : Fin 9 ↪ Fin 32 :=
  ⟨fun i => h (coreLabel i),fun _ _ e => Fin.ext (congrArg (fun v : Fin 17 => v.val) (h.injective e))⟩
noncomputable def pinSet : Finset (Fin 9) := {0,2,6,8}
def Pinned (g : Fin 9 → Fin 32) := ∀ i∈pinSet, g i=start i
def Legal (g : Fin 9 → Fin 32) := ∀ i j, Tree (coreLabel i) (coreLabel j) → Host (g i) (g j)
def Full (h : Fin 17 → Fin 32) := ∀ i j, Tree i j → Host (h i) (h j)
def parent (l : Fin 8) : Fin 9 := ([0,0,0,2,6,8,8,8] : List (Fin 9)).get! l.val
def sign (l : Fin 8) : Bool := decide (l.val<2 ∨ l.val=5 ∨ l.val=6)
def arcList : List (Fin 17 × Fin 17) :=
  [(1,0),(2,1),(2,3),(3,4),(5,4),(6,5),(6,7),(7,8),
   (0,9),(0,10),(11,0),(12,2),(13,6),(8,14),(8,15),(16,8)]

theorem arcs_exact : ∀ i j, Tree i j ↔ (i,j)∈arcList := by decide
theorem leaf_model : (∀ (i : Fin 9) (l : Fin 8),
    let w : Fin 17 := ⟨9+l.val,by omega⟩
    (Tree (coreLabel i) w ↔ i=parent l ∧ sign l=true) ∧
    (Tree w (coreLabel i) ↔ i=parent l ∧ sign l=false)) ∧
    (∀ i, i∈pinSet ↔ ∃ l, parent l=i) := by decide

theorem original_legal : Legal start := by unfold Legal; decide

/-- The booleans choose whether to transpose the first and second pair. -/
def layout (s t : Bool) (w : Fin 32) (i : Fin 9) : Fin 32 :=
  ([0,if s then 3 else 1,2,if s then 1 else 3,w,if t then 7 else 5,
    6,if t then 5 else 7,8] : List (Fin 32)).get! i.val

private theorem pair_order {a b u v : Fin 32} (left : u=a ∨ u=b) (right : v=a ∨ v=b)
    (distinct : u≠v) : (u=a ∧ v=b) ∨ (u=b ∧ v=a) := by
  rcases left with h|h <;> rcases right with q|q
  · exact False.elim (distinct (h.trans q.symm))
  · exact Or.inl ⟨h,q⟩
  · exact Or.inr ⟨h,q⟩
  · exact False.elim (distinct (h.trans q.symm))

private theorem pair_states (g : Fin 9 ↪ Fin 32) (p : Pinned g) (ok : Legal g) :
    ∃ s t : Bool, ∀ i, g i=layout s t (g 4) i := by
  have avoid (i : Fin 9) (hi : i∉pinSet) : ∀ a∈pinSet, g i≠start a := by
    intro a ha eq
    exact hi ((g.injective (eq.trans (p a ha).symm)).symm ▸ ha)
  have gateA : ∀ v : Fin 32, (∀ a∈pinSet, v≠start a) → Host 2 v → v=1 ∨ v=3 := by decide
  have gateB : ∀ v : Fin 32, (∀ a∈pinSet, v≠start a) → Host 6 v → v=5 ∨ v=7 := by decide
  have two : g 2=2 := p 2 (by decide)
  have six : g 6=6 := p 6 (by decide)
  have left := pair_order (gateA _ (avoid 1 (by decide)) (two ▸ ok 2 1 (by decide)))
    (gateA _ (avoid 3 (by decide)) (two ▸ ok 2 3 (by decide)))
    (fun h => (by decide : (1 : Fin 9)≠3) (g.injective h))
  have right := pair_order (gateB _ (avoid 5 (by decide)) (six ▸ ok 6 5 (by decide)))
    (gateB _ (avoid 7 (by decide)) (six ▸ ok 6 7 (by decide)))
    (fun h => (by decide : (5 : Fin 9)≠7) (g.injective h))
  have leftBit : ∃ s : Bool, g 1=(if s then 3 else 1) ∧ g 3=(if s then 1 else 3) := by
    rcases left with h|h
    · exact ⟨false,h⟩
    · exact ⟨true,h⟩
  have rightBit : ∃ t : Bool, g 5=(if t then 7 else 5) ∧ g 7=(if t then 5 else 7) := by
    rcases right with h|h
    · exact ⟨false,h⟩
    · exact ⟨true,h⟩
  obtain ⟨s,h₁,h₃⟩ := leftBit
  obtain ⟨t,h₅,h₇⟩ := rightBit
  refine ⟨s,t,fun i => ?_⟩
  have alternatives : ∀ k : Fin 9, k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 ∨ k=6 ∨ k=7 ∨ k=8 := by decide
  rcases alternatives i with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact p 0 (by decide)
  · exact h₁
  · exact two
  · exact h₃
  · rfl
  · exact h₅
  · exact six
  · exact h₇
  · exact p 8 (by decide)

/-- Across every legal pinned core there are only two shapes: the initial core
or both transpositions simultaneously with central label 4 sent outside. -/
theorem rigid_core (g : Fin 9 ↪ Fin 32) (p : Pinned g) (ok : Legal g) :
    (∀ i, g i=start i) ∨ (9≤(g 4).val ∧ ∀ i, g i=layout true true (g 4) i) := by
  obtain ⟨s,t,h⟩ := pair_states g p ok
  have valid : Function.Injective (layout s t (g 4)) ∧ Legal (layout s t (g 4)) := by
    have eq : (⇑g)=layout s t (g 4) := funext h
    exact eq ▸ And.intro g.injective ok
  have screen : ∀ (a b : Bool) (w : Fin 32), Function.Injective (layout a b w) →
      Legal (layout a b w) → (a=false ∧ b=false ∧ w=4) ∨ (a=true ∧ b=true ∧ 9≤w.val) := by
    unfold Legal; decide
  rcases screen s t (g 4) valid.1 valid.2 with ⟨rfl,rfl,hw⟩|⟨rfl,rfl,hw⟩
  · exact Or.inl (fun i => (h i).trans (hw ▸ (by decide : ∀ j, layout false false 4 j=start j) i))
  · exact Or.inr ⟨hw,h⟩

private def baseCopy : Fin 17 ↪ Fin 32 :=
  ⟨fun i => ([0,3,2,1,12,7,6,5,8,4,9,13,14,15,10,11,16] : List (Fin 32)).get! i.val,by decide⟩
noncomputable def fullAt (z : Fin 32) : Fin 17 ↪ Fin 32 :=
  baseCopy.trans (Equiv.swap (12 : Fin 32) z).toEmbedding

theorem all_destinations (z : Fin 32) (hz : 12≤z.val) :
    Full (fullAt z) ∧ Pinned (restrictCore (fullAt z)) ∧
    ∀ i, restrictCore (fullAt z) i=layout true true z i := by
  exact (by unfold Full Pinned; decide : ∀ w : Fin 32, 12≤w.val →
    Full (fullAt w) ∧ Pinned (restrictCore (fullAt w)) ∧
    ∀ i, restrictCore (fullAt w) i=layout true true w i) z hz

end SumnerLocal.ThreeArmBounds.Pivot.LeafHall.Exchange.Forced17

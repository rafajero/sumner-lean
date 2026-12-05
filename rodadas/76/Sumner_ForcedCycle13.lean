import Sumner_IndependentSites

namespace SumnerLocal.ThreeArmBounds.Pivot.LeafHall.Exchange

namespace CycleCriterion.OneSite
variable {H V : Type} {f g : H ↪ V} {x z : V}

/-- A transposition of two occupied labels is a component disjoint from the open chain. -/
theorem two_cycle_off_chain (E : OneSite f g x z) (i j : H)
    (first : g i=f j) (second : g j=f i) : E.label i ≠ E.root := by
  have t₁ : E.turn (some i)=some j := E.before.injective ((E.turn_spec (some i)).trans first)
  have t₂ : E.turn (some j)=some i := E.before.injective ((E.turn_spec (some j)).trans second)
  let inside (a : Option H) := a=some i ∨ a=some j
  have stable {a b} (walk : EqvGen E.Step a b) : inside a ↔ inside b := by
    induction walk with
    | rel a b step =>
      have h : E.turn a=b := step
      constructor
      · rintro (rfl|rfl)
        · exact Or.inr (h.symm.trans t₁)
        · exact Or.inl (h.symm.trans t₂)
      · rintro (rfl|rfl)
        · exact Or.inr (E.turn.injective (h.trans t₂.symm))
        · exact Or.inl (E.turn.injective (h.trans t₁.symm))
    | refl => exact Iff.rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih jh => exact ih.trans jh
  intro eq
  have hit : inside none := (stable ((E.part_eq_iff (some i) none).mp eq)).mp (Or.inl rfl)
  rcases hit with h | h <;> cases h

end CycleCriterion.OneSite

namespace Forced13
open Finset MixedBrooms.Attachment.Graft
set_option maxRecDepth 12000
set_option maxHeartbeats 12000000

/-- Bit j of row i encodes the arc i → j. The order-13 tree consists of the core
0–1–2–3–4–5 and seven leaves. Its orientation is listed in the round record. -/
def treeRows : List ℕ := [192,1,10,16,32,3072,0,0,1,4,0,0,32]
def hostRows : List ℕ := [208,16777193,11,49,131046,453,524172,1048332,2096653,4193325,
  8386605,16773165,16769069,16760877,16744493,16711725,16646189,16515133,16252989,
  15728765,14680317,12583421,8389629,2045]

def Tree (i j : Fin 13) : Prop := (treeRows.get! i.val).testBit j.val = true
def Host (i j : Fin 24) : Prop := (hostRows.get! i.val).testBit j.val = true
instance : DecidableRel Tree := fun _ _ => inferInstanceAs (Decidable (_ = true))
instance : DecidableRel Host := fun _ _ => inferInstanceAs (Decidable (_ = true))

def coreLabel (i : Fin 6) : Fin 13 := ⟨i.val,by omega⟩
def start : Fin 6 ↪ Fin 24 := ⟨fun i => ⟨i.val,by omega⟩,fun _ _ h => Fin.ext (congrArg (fun v : Fin 24 => v.val) h)⟩
def restrictCore (h : Fin 13 ↪ Fin 24) : Fin 6 ↪ Fin 24 :=
  ⟨fun i => h (coreLabel i),fun _ _ e => Fin.ext (congrArg (fun v : Fin 13 => v.val) (h.injective e))⟩
def parent (l : Fin 7) : Fin 6 := ([0,0,0,2,5,5,5] : List (Fin 6)).get! l.val
def sign (l : Fin 7) : Bool := decide (l.val < 2 ∨ l.val=4 ∨ l.val=5)
def Sees (l : Fin 7) (v : Fin 24) : Prop :=
  if sign l then Host (start (parent l)) v else Host v (start (parent l))
instance (l v) : Decidable (Sees l v) := by unfold Sees; infer_instance
noncomputable abbrev old := board Host parent sign start

theorem old_mem (l : Fin 7) (v : Fin 24) : v ∈ old l ↔
    (∀ i : Fin 6, start i ≠ v) ∧ Sees l v := by
  rw [old,board,mem_candidates,mem_free]
  rfl

def arcList : List (Fin 13 × Fin 13) :=
  [(1,0),(2,1),(2,3),(3,4),(4,5),(0,6),(0,7),(8,0),(9,2),(5,10),(5,11),(12,5)]

theorem arcs_exact : ∀ i j, Tree i j ↔ (i,j) ∈ arcList := by decide

theorem leaf_model : ∀ (i : Fin 6) (l : Fin 7),
    let w : Fin 13 := ⟨6+l.val,by omega⟩
    (Tree (coreLabel i) w ↔ i=parent l ∧ sign l=true) ∧
    (Tree w (coreLabel i) ↔ i=parent l ∧ sign l=false) := by decide

theorem original_legal : ∀ i j, Tree (coreLabel i) (coreLabel j) → Host (start i) (start j) := by decide

private def sixLeaves : Fin 6 ↪ Fin 7 :=
  ⟨fun i => ([0,2,3,4,5,6] : List (Fin 7)).get! i.val,by decide⟩
private def sixSites : Fin 6 ↪ Fin 24 :=
  ⟨fun i => ([6,10,11,7,8,12] : List (Fin 24)).get! i.val,by decide⟩

/-- There are seven labelled leaves, and the initial legal embedding places exactly six. -/
theorem initial_rank : rank old=6 := by
  have low : Matches old 6 := ⟨sixLeaves,sixSites,fun j => (old_mem _ _).mpr
    ((by decide : ∀ i, (∀ k, start k ≠ sixSites i) ∧ Sees (sixLeaves i) (sixSites i)) j)⟩
  let other : Finset (Fin 7) := {2,3,6}
  let room : Finset (Fin 24) := {6,7,8}
  have high := cover_bound old other room (by
    intro l outside v edge
    exact (by decide : ∀ l : Fin 7, l ∉ other → ∀ v : Fin 24,
      ((∀ i, start i ≠ v) ∧ Sees l v) → v ∈ room) l outside v ((old_mem _ _).mp edge))
  have counts : room.card + other.card=6 := by decide
  exact le_antisymm (high.trans_eq counts) ((matches_iff _ _).mp low)

def Full (h : Fin 13 → Fin 24) : Prop := ∀ u v, Tree u v → Host (h u) (h v)
def Pinned (h : Fin 13 → Fin 24) : Prop := h 0=0 ∧ h 2=2 ∧ h 5=5

private def baseCopy : Fin 13 ↪ Fin 24 :=
  ⟨fun i => ([0,3,2,1,9,5,4,6,10,11,7,8,12] : List (Fin 24)).get! i.val,by decide⟩
noncomputable def fullAt (z : Fin 24) : Fin 13 ↪ Fin 24 := baseCopy.trans (Equiv.swap (9 : Fin 24) z).toEmbedding

theorem all_destinations (z : Fin 24) (hz : 9 ≤ z.val) : Full (fullAt z) ∧ Pinned (fullAt z) := by
  exact (by unfold Full Pinned; decide : ∀ y : Fin 24, 9 ≤ y.val → Full (fullAt y) ∧ Pinned (fullAt y)) z hz

/-- The two possible shapes of every legal pinned core, even before checking leaves.
The second alternative includes the compulsory detached transposition. -/
theorem rigid_core (g : Fin 6 ↪ Fin 24) (p : g 0=0) (q : g 2=2) (r : g 5=5)
    (body : ∀ i j, Tree (coreLabel i) (coreLabel j) → Host (g i) (g j)) :
    (g 1=1 ∧ g 3=3 ∧ g 4=4) ∨ (g 1=3 ∧ g 3=1 ∧ 9≤(g 4).val) := by
  have fresh (i : Fin 6) (hi : i≠0 ∧ i≠2 ∧ i≠5) :
      g i ≠ 0 ∧ g i ≠ 2 ∧ g i ≠ 5 :=
    ⟨fun e => hi.1 (g.injective (e.trans p.symm)),
      fun e => hi.2.1 (g.injective (e.trans q.symm)),
      fun e => hi.2.2 (g.injective (e.trans r.symm))⟩
  have choices : ∀ v, Host 2 v → v≠0 → v=1 ∨ v=3 := by decide
  have c := choices _ (q ▸ body 2 1 (by decide)) (fresh 1 (by decide)).1
  have b := choices _ (q ▸ body 2 3 (by decide)) (fresh 3 (by decide)).1
  have distinct : g 1≠g 3 := fun eq => (by decide : (1 : Fin 6)≠3) (g.injective eq)
  rcases b with one | three
  · have new1 := c.resolve_left (fun eq => distinct (eq.trans one.symm))
    have bound : ∀ v, Host 1 v → Host v 5 → v≠0 → v≠3 → 9≤v.val := by decide
    have other : g 4≠3 := fun eq => (by decide : (4 : Fin 6)≠1) (g.injective (eq.trans new1.symm))
    exact Or.inr ⟨new1,one,bound _ (one ▸ body 3 4 (by decide)) (r ▸ body 4 5 (by decide))
      (fresh 4 (by decide)).1 other⟩
  · have only : ∀ v, Host 3 v → v≠0 → v≠5 → v=4 := by decide
    exact Or.inl ⟨c.resolve_right (fun eq => distinct (eq.trans three.symm)),three,
      only _ (three ▸ body 3 4 (by decide)) (fresh 4 (by decide)).1 (fresh 4 (by decide)).2.2⟩

/-- Even with no leaf assignment requested, every legal pinned one-site movement needs
a nontrivial cycle. In fact the initial core admits no legal simple open chain. -/
theorem no_legal_chain (g : Fin 6 ↪ Fin 24) (p : g 0=0) (q : g 2=2) (r : g 5=5)
    (body : ∀ i j, Tree (coreLabel i) (coreLabel j) → Host (g i) (g j))
    {x z : Fin 24} (E : CycleCriterion.OneSite start g x z) :
    g 1≠start 1 ∧ E.label 1≠E.root := by
  rcases rigid_core g p q r body with ⟨c,b,a⟩ | ⟨c,b,_⟩
  · have same : g=start := by
      apply Function.Embedding.ext
      intro i
      have cases6 : ∀ k : Fin 6, k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 := by decide
      rcases cases6 i with rfl|rfl|rfl|rfl|rfl|rfl
      · exact p
      · exact c
      · exact q
      · exact b
      · exact a
      · exact r
    exact False.elim (E.endpoints.1.2 (same.symm ▸ E.endpoints.1.1))
  · exact ⟨fun eq => (by decide : (3 : Fin 24)≠1) (c.symm.trans eq),
      E.two_cycle_off_chain 1 3 c b⟩

/-- Every full embedding fixing the three labelled parents swaps the two old labels
1 and 3 and sends 4 to one of exactly fifteen possible new sites. -/
theorem forced_targets (h : Fin 13 ↪ Fin 24) (fits : Full h) (pins : Pinned h) :
    h 1=3 ∧ h 3=1 ∧ 9 ≤ (h 4).val := by
  obtain ⟨p,q,r⟩ := pins
  rcases rigid_core (restrictCore h) p q r (fun i j edge => fits _ _ edge) with ⟨_,_,noRoom⟩ | yes
  · change h 4=4 at noRoom
    let four : Fin 4 ↪ Fin 13 :=
      ⟨fun i => ([6,7,10,11] : List (Fin 13)).get! i.val,by decide⟩
    let pool : Finset (Fin 24) := {6,7,8}
    have arcs : ∀ i : Fin 4, Tree 0 (four i) ∨ Tree 5 (four i) := by decide
    have limited : (univ : Finset (Fin 4)).map (four.trans h) ⊆ pool := by
      intro v hv
      obtain ⟨i,_,rfl⟩ := mem_map.mp hv
      have unused {j : Fin 13} {w : Fin 24} (atJ : h j=w) (ne : four i≠j) : h (four i)≠w :=
        fun eq => ne (h.injective (eq.trans atJ.symm))
      have distinct := (by decide : ∀ k, four k≠0 ∧ four k≠2 ∧ four k≠4) i
      have only : ∀ w : Fin 24, (Host 0 w ∨ Host 5 w) →
          w≠0 → w≠2 → w≠4 → w∈pool := by decide
      exact only _ ((arcs i).imp (fun edge => p ▸ fits _ _ edge) (fun edge => r ▸ fits _ _ edge))
        (unused p distinct.1) (unused q distinct.2.1) (unused noRoom distinct.2.2)
    have small := card_le_card limited
    rw [card_map] at small
    have bound : ¬ (univ : Finset (Fin 4)).card ≤ pool.card := by decide
    exact False.elim (bound small)
  · exact yes

private theorem names (z : Fin 24) (hz : 9 ≤ z.val) :
    (fullAt z) 1=3 ∧ (fullAt z) 3=1 ∧ (fullAt z) 4=z := by
  exact (by decide : ∀ w : Fin 24, 9≤w.val →
    fullAt w 1=3 ∧ fullAt w 3=1 ∧ fullAt w 4=w) z hz

/-- Classification over every possible target core and every assignment of leaves. -/
theorem completion_iff (g : Fin 6 ↪ Fin 24) :
    (∃ h : Fin 13 ↪ Fin 24, Full h ∧ Pinned h ∧ restrictCore h=g) ↔
    ∃ z : Fin 24, 9≤z.val ∧ g=restrictCore (fullAt z) := by
  constructor
  · rintro ⟨h,ok,pins,rfl⟩
    obtain ⟨hc,hb,hz⟩ := forced_targets h ok pins
    refine ⟨h 4,hz,?_⟩
    obtain ⟨pc,pb,pa⟩ := names (h 4) hz
    have pin := (all_destinations _ hz).2
    apply Function.Embedding.ext
    intro i
    have cases6 : ∀ k : Fin 6, k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 := by decide
    rcases cases6 i with rfl|rfl|rfl|rfl|rfl|rfl
    · exact pins.1.trans pin.1.symm
    · exact hc.trans pc.symm
    · exact pins.2.1.trans pin.2.1.symm
    · exact hb.trans pb.symm
    · exact pa.symm
    · exact pins.2.2.trans pin.2.2.symm
  · rintro ⟨z,hz,rfl⟩
    exact ⟨fullAt z,(all_destinations z hz).1,(all_destinations z hz).2,rfl⟩

theorem one_site (z : Fin 24) (hz : 9 ≤ z.val) :
    CycleCriterion.OneSite start (restrictCore (fullAt z)) 4 z := by
  have fin : ∀ w : Fin 24, 9≤w.val → ∀ v : Fin 24,
      (((∃ i, start i=v) ∧ ¬∃ i, restrictCore (fullAt w) i=v) ↔ v=4) ∧
      (((∃ i, restrictCore (fullAt w) i=v) ∧ ¬∃ i, start i=v) ↔ v=w) := by decide
  exact ⟨Set.ext (fun v => (fin z hz v).1),Set.ext (fun v => (fin z hz v).2)⟩

/-- The moved label 1 belongs to a nontrivial cycle off the open chain for every
one-site completion. This quantifies over all endpoints and all full target copies. -/
theorem cycle_unavoidable (h : Fin 13 ↪ Fin 24) (ok : Full h) (pins : Pinned h)
    {x z : Fin 24} (E : CycleCriterion.OneSite start (restrictCore h) x z) :
    restrictCore h 1 ≠ start 1 ∧ E.label 1 ≠ E.root := by
  obtain ⟨hc,hb,_⟩ := forced_targets h ok pins
  exact ⟨fun eq => (by decide : (3 : Fin 24) ≠ 1) (hc.symm.trans eq),
    E.two_cycle_off_chain 1 3 hc hb⟩

end Forced13
end SumnerLocal.ThreeArmBounds.Pivot.LeafHall.Exchange

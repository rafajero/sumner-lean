import Lean

/-! The reverse attachment p → g; c → p, c → x, c → y.
A standalone treatment on labelled slots, using only Lean's core library. -/
namespace SumnerLocal.ReverseAttachment

inductive Mark where | a | b | d
  deriving DecidableEq
open Mark

def next : Mark → Mark | a => b | b => d | d => a
def prev : Mark → Mark | a => d | b => a | d => b

inductive Cell (U : Type) where
  | orig | old | mark (m : Mark) | free (u : U)
  deriving DecidableEq
open Cell
variable {U A : Type}

def Apart (g p c x y : A) := g ≠ p ∧ g ≠ c ∧ g ≠ x ∧ g ≠ y ∧
  p ≠ c ∧ p ≠ x ∧ p ≠ y ∧ c ≠ x ∧ c ≠ y ∧ x ≠ y

def At (T : A → A → Prop) (g : A) := ∃ p c x y,
  Apart g p c x y ∧ T p g ∧ T c p ∧ T c x ∧ T c y

/-- Transport from the labelled board to actual vertices. The injection
preserves distinctness of all five roles and the four required arcs. -/
theorem map_at {V W : Type} {T : V → V → Prop} {G : W → W → Prop}
    (loc : V → W) (inj : ∀ ⦃i j⦄, loc i = loc j → i = j)
    (edges : ∀ i j, T i j → G (loc i) (loc j)) {s : V} (hs : At T s) : At G (loc s) := by
  obtain ⟨p,c,x,y,dist,pg,cp,cx,cy⟩ := hs
  obtain ⟨d₁,d₂,d₃,d₄,d₅,d₆,d₇,d₈,d₉,d₁₀⟩ := dist
  have ne {i j : V} (h : i ≠ j) : loc i ≠ loc j := fun e => h (inj e)
  exact ⟨loc p,loc c,loc x,loc y,⟨ne d₁,ne d₂,ne d₃,ne d₄,ne d₅,ne d₆,ne d₇,ne d₈,
    ne d₉,ne d₁₀⟩,edges _ _ pg,edges _ _ cp,edges _ _ cx,edges _ _ cy⟩

/-- Only the forced arcs of the blocked board and the old edge p → g.
The tournament law is required just for the two types of pairs used below. -/
structure Frame (T : Cell U → Cell U → Prop) : Prop where
  parent_orig : T old orig
  cycle : ∀ m, T (mark m) (mark (next m))
  mark_old : ∀ m, T (mark m) old
  old_free : ∀ u, T old (free u)
  free_mark : ∀ u m, T (free u) (mark m)
  free_pair : ∀ u v, u ≠ v → T (free u) (free v) ∨ T (free v) (free u)
  orig_pair : ∀ u, T orig (free u) ∨ T (free u) orig

theorem two_others {a₀ b₀ d₀ : U} (hab : a₀ ≠ b₀) (had : a₀ ≠ d₀) (hbd : b₀ ≠ d₀)
    (w : U) : ∃ x y, w ≠ x ∧ w ≠ y ∧ x ≠ y := by
  by_cases ha : w = a₀
  · subst w; exact ⟨b₀,d₀,hab,had,hbd⟩
  by_cases hb : w = b₀
  · subst w; exact ⟨a₀,d₀,Ne.symm hab,hbd,had⟩
  exact ⟨a₀,b₀,ha,hb,hab⟩

/-- For every position, we can either retain g or put g at that position.
For a free vertex w these two placements exchange the roles of g and p. -/
theorem stay_or_move {T : Cell U → Cell U → Prop} (f : Frame T)
    {a₀ b₀ d₀ : U} (hab : a₀ ≠ b₀) (had : a₀ ≠ d₀) (hbd : b₀ ≠ d₀)
    (s : Cell U) (alt : s ≠ orig) : At T orig ∨ At T s := by
  obtain ⟨u,v,hne,huv⟩ : ∃ u v, u ≠ v ∧ T (free u) (free v) := by
    cases f.free_pair _ _ hab with
    | inl h => exact ⟨_,_,hab,h⟩
    | inr h => exact ⟨_,_,Ne.symm hab,h⟩
  cases s with
  | orig => exact (alt rfl).elim
  | old =>
    exact Or.inr ⟨mark a,free u,mark b,mark d,by simp [Apart],f.mark_old _,
      f.free_mark _ _,f.free_mark _ _,f.free_mark _ _⟩
  | mark m =>
    have dist : Apart (mark m : Cell U) (mark (prev m)) (free u) (mark (next m)) (free v) := by
      cases m <;> simp [Apart,prev,next,hne]
    have edge : T (mark (prev m)) (mark m) := by
      cases m <;> exact f.cycle _
    exact Or.inr ⟨_,_,_,_,dist,edge,f.free_mark _ _,f.free_mark _ _,huv⟩
  | free w =>
    obtain ⟨x,y,hwx,hwy,hxy⟩ := two_others hab had hbd w
    cases f.orig_pair w with
    | inl h => exact Or.inr ⟨orig,old,free x,free y,by simp [Apart,hwx,hwy,hxy],
        h,f.parent_orig,f.old_free _,f.old_free _⟩
    | inr h => exact Or.inl ⟨free w,old,free x,free y,by simp [Apart,hwx,hwy,hxy],
        h,f.old_free _,f.old_free _,f.old_free _⟩

theorem all_after_failure {T : Cell U → Cell U → Prop} (f : Frame T)
    {a₀ b₀ d₀ : U} (hab : a₀ ≠ b₀) (had : a₀ ≠ d₀) (hbd : b₀ ≠ d₀)
    (failed : ¬ At T orig) (s : Cell U) : At T s ↔ s ≠ orig := by
  constructor
  · intro hs he; exact failed (he ▸ hs)
  · intro hs
    exact (stay_or_move f hab had hbd s hs).resolve_left failed

theorem relocation_iff {T : Cell U → Cell U → Prop} (f : Frame T)
    {a₀ b₀ d₀ : U} (hab : a₀ ≠ b₀) (had : a₀ ≠ d₀) (hbd : b₀ ≠ d₀)
    (K : Cell U → Prop) (failed : ¬ At T orig) :
    (∃ s, K s ∧ At T s) ↔ ∃ s, K s ∧ s ≠ orig := by
  constructor <;> intro h <;> obtain ⟨s,hk,hs⟩ := h
  · exact ⟨s,hk,(all_after_failure f hab had hbd failed s).mp hs⟩
  · exact ⟨s,hk,(all_after_failure f hab had hbd failed s).mpr hs⟩

/-- For n = k+6: k+4 free vertices, the three marks, old parent, old g,
fixed anchor and k other frozen vertices. -/
inductive Venue (k : Nat) where
  | inside (s : Cell (Fin (k+4))) | anchor | extra (j : Fin k)
  deriving DecidableEq
open Venue

def bit (b : Bool) : Nat := if b then 1 else 0
def tally : (k : Nat) → (Fin k → Bool) → Nat
  | 0, _ => 0
  | k+1, f => bit (f 0) + tally k (fun j => f j.succ)

theorem tally_le (k) (f : Fin k → Bool) : tally k f ≤ k := by
  induction k with
  | zero => exact Nat.le_refl _
  | succ k ih =>
    have hh := ih (fun j => f j.succ)
    simp only [tally]
    cases f 0 <;> simp [bit] <;> omega

theorem tally_const (k) (b : Bool) : tally k (fun _ => b) = if b then k else 0 := by
  induction k with
  | zero => cases b <;> rfl
  | succ k ih => cases b <;> simp_all [tally,bit] <;> omega

/-- Counts compatible vertices other than the anchor, in disjoint classes. -/
def degree {k} (K : Venue k → Bool) :=
  bit (K (inside orig)) + bit (K (inside old)) +
  bit (K (inside (mark a))) + bit (K (inside (mark b))) + bit (K (inside (mark d))) +
  tally (k+4) (fun u => K (inside (free u))) + tally k (fun j => K (extra j))

theorem host_order (k : Nat) : 1 + degree (k:=k) (fun _ => true) = 2*(k+6)-2 := by
  simp [degree,tally_const,bit]; omega

theorem by_degree {k} {T : Cell (Fin (k+4)) → Cell (Fin (k+4)) → Prop} (f : Frame T)
    (K : Venue k → Bool) (original : K (inside orig) = true)
    (large : k+2 ≤ degree K) : ∃ s, K (inside s) = true ∧ At T s := by
  let i : Fin (k+4) := ⟨0,by omega⟩
  let j : Fin (k+4) := ⟨1,by omega⟩
  let l : Fin (k+4) := ⟨2,by omega⟩
  have hij : i ≠ j := fun h => Nat.noConfusion (congrArg Fin.val h)
  have hil : i ≠ l := fun h => Nat.noConfusion (congrArg Fin.val h)
  have hjl : j ≠ l := by intro h; have e := congrArg Fin.val h; change 1 = 2 at e; contradiction
  by_cases works : At T orig
  · exact ⟨orig,original,works⟩
  apply (relocation_iff f hij hil hjl _ works).mpr
  apply Classical.byContradiction
  intro h
  have miss (s : Cell (Fin (k+4))) (hs : s ≠ orig) : K (inside s) = false := by
    cases eq : K (inside s) with
    | false => rfl
    | true => exact (h ⟨s,eq,hs⟩).elim
  have free0 : (fun u => K (inside (free u))) = fun _ => false :=
    funext (fun u => miss (free u) (by intro e; cases e))
  have ub := tally_le k (fun z => K (extra z))
  simp only [degree,original,miss old (by intro e; cases e),miss (mark a) (by intro e; cases e),
    miss (mark b) (by intro e; cases e),miss (mark d) (by intro e; cases e),free0,tally_const,bit] at large
  simp at large
  omega

/-- Instantiation: degree at h is the in- or out-degree prescribed by h--g. -/
theorem signed_degree {k} (G : Venue k → Venue k → Bool) (outward : Bool)
    (f : Frame (fun i j => G (inside i) (inside j) = true))
    (original : (if outward then G anchor (inside orig) else G (inside orig) anchor) = true)
    (large : k+2 ≤ degree (fun z => if outward then G anchor z else G z anchor)) :
    ∃ s, (if outward then G anchor (inside s) else G (inside s) anchor) = true ∧
      At (fun i j => G (inside i) (inside j) = true) s := by
  exact by_degree f (fun z => if outward then G anchor z else G z anchor) original large


namespace Sharp

/-- The old g beats every marked or free vertex and loses to the old parent. -/
def cellArc {k : Nat} : Cell (Fin (k+4)) → Cell (Fin (k+4)) → Bool
  | orig, orig | old, old => false
  | old, orig | orig, mark _ | orig, free _ => true
  | orig, old | mark _, orig | free _, orig => false
  | mark m, mark j => decide (j = next m)
  | mark _, old | old, free _ | free _, mark _ => true
  | old, mark _ | free _, old | mark _, free _ => false
  | free u, free v => decide (u.val < v.val)

def arc {k} : Venue k → Venue k → Bool
  | inside i, inside j => cellArc i j
  | anchor, inside j => decide (j = orig)
  | inside i, anchor => decide (i ≠ orig)
  | anchor, anchor => false
  | anchor, extra _ | inside _, extra _ => true
  | extra _, anchor | extra _, inside _ => false
  | extra i, extra j => decide (i.val < j.val)

theorem cell_law {k} (i j : Cell (Fin (k+4))) :
    cellArc i j = true ↔ i ≠ j ∧ cellArc j i = false := by
  cases i <;> cases j <;> simp [cellArc]
  · rename_i i j
    cases i <;> cases j <;> decide
  · rename_i i j
    constructor
    · intro lt; exact ⟨(fun h => (Nat.ne_of_lt lt) (congrArg Fin.val h)),by omega⟩
    · rintro ⟨hne,hge⟩
      have ne : i.val ≠ j.val := fun h => hne (Fin.ext h)
      omega

theorem tournament {k} (i j : Venue k) :
    arc i j = true ↔ i ≠ j ∧ arc j i = false := by
  cases i <;> cases j <;> simp [arc]
  · exact cell_law _ _
  · rename_i i j
    constructor
    · intro lt; exact ⟨(fun h => (Nat.ne_of_lt lt) (congrArg Fin.val h)),by omega⟩
    · rintro ⟨hne,hge⟩
      have ne : i.val ≠ j.val := fun h => hne (Fin.ext h)
      omega

theorem blocked_frame (k) : Frame (fun i j : Cell (Fin (k+4)) => cellArc i j = true) := by
  constructor
  · rfl
  · intro m; simp [cellArc]
  · intro m; rfl
  · intro u; rfl
  · intro u m; rfl
  · intro u v ne
    have diff : u.val ≠ v.val := fun h => ne (Fin.ext h)
    simp [cellArc]; omega
  · intro u; exact Or.inl rfl

/-- All external edges of the flattened tree: h → g and the k leaves at h.
The three flattened edges and p → g are in blocked_frame. -/
theorem attachments (k) : arc (k:=k) anchor (inside orig) = true ∧
    (∀ j : Fin k, arc anchor (extra j) = true) := by
  exact ⟨rfl,fun _ => rfl⟩

theorem degree_at_anchor (k) : degree (arc (k:=k) anchor) = k+1 := by
  simp [degree,arc,bit,tally_const]; omega

theorem fixed_fails (k) : ¬ At (fun i j : Cell (Fin (k+4)) => cellArc i j = true) orig := by
  rintro ⟨p,c,x,y,distinct,pg,cp,cx,cy⟩
  have ep : p = old := by cases p <;> simp_all [cellArc]
  subst p
  obtain ⟨m,rfl⟩ : ∃ m, c = mark m := by cases c <;> simp_all [cellArc]
  have targets (z : Cell (Fin (k+4))) (hz : cellArc (mark m) z = true) :
      z = old ∨ z = mark (next m) := by cases z <;> simp_all [cellArc]
  rcases targets x cx with rfl | rfl <;> rcases targets y cy with rfl | rfl <;>
    simp [Apart] at distinct

theorem no_repair (k) : ¬ ∃ s, arc (k:=k) anchor (inside s) = true ∧
    At (fun i j => arc (inside i) (inside j) = true) s := by
  rintro ⟨s,hs,ht⟩
  have e : s = orig := by simpa [arc] using hs
  exact fixed_fails k (e ▸ ht)

end Sharp

end SumnerLocal.ReverseAttachment
#print axioms SumnerLocal.ReverseAttachment.map_at
#print axioms SumnerLocal.ReverseAttachment.two_others
#print axioms SumnerLocal.ReverseAttachment.stay_or_move
#print axioms SumnerLocal.ReverseAttachment.all_after_failure
#print axioms SumnerLocal.ReverseAttachment.relocation_iff
#print axioms SumnerLocal.ReverseAttachment.tally_le
#print axioms SumnerLocal.ReverseAttachment.tally_const
#print axioms SumnerLocal.ReverseAttachment.host_order
#print axioms SumnerLocal.ReverseAttachment.by_degree
#print axioms SumnerLocal.ReverseAttachment.signed_degree
#print axioms SumnerLocal.ReverseAttachment.Sharp.cell_law
#print axioms SumnerLocal.ReverseAttachment.Sharp.tournament
#print axioms SumnerLocal.ReverseAttachment.Sharp.blocked_frame
#print axioms SumnerLocal.ReverseAttachment.Sharp.attachments
#print axioms SumnerLocal.ReverseAttachment.Sharp.degree_at_anchor
#print axioms SumnerLocal.ReverseAttachment.Sharp.fixed_fails
#print axioms SumnerLocal.ReverseAttachment.Sharp.no_repair

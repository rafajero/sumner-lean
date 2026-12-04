import Sumner_Packets
import Sumner_MixedLengths

namespace SumnerLocal.ThreeArmBounds.Figure
open Finset MixedBrooms
open MixedBrooms.Attachment.Turn.Labels
open scoped Classical

noncomputable def direct (A B : Figure) := A.attach B true false
noncomputable def up (A : Figure) := direct vertex A
noncomputable def path (A : Figure) : ℕ → Figure
  | 0 => A
  | s+1 => up (path A s)

/-- The roots of C and B are consecutive children of the root of A.
Their two original arcs are A→B and C→B. -/
noncomputable def reverseFork (A B C : Figure) := (A.attach C false false).attach B true true

/-- The original arcs among these four roots are A→B, C→B and D→C. -/
noncomputable def reverseTwo (A B C D : Figure) :=
  ((A.attach D false false).attach C false true).attach B true true

noncomputable def firstFork : Figure :=
  direct (reverseTwo vertex vertex (direct (direct vertex vertex) vertex) vertex) vertex

/-- The dual tree, starting at its tip. The two directed paths and the
private leaf use the same local labels as the independent rooted-tree description. -/
noncomputable def arm (outLeaf : Bool) (s r : ℕ) : Figure :=
  let u₁ := path (up firstFork) s
  let tip := if outLeaf then reverseFork vertex (up u₁) vertex else up (direct (up u₁) vertex)
  path tip r

noncomputable def family (k j c : Tree.Specs) (toJ toC : Bool) : Figure :=
  let K := arm k.outLeaf k.beforeFork k.afterFork
  let J := arm j.outLeaf j.beforeFork j.afterFork
  let C := arm c.outLeaf c.beforeFork c.afterFork
  if toJ then (if toC then reverseFork J K C else direct J (direct K C))
  else if toC then direct C (direct K J) else direct (direct K J) C

def order (A : Figure) := Fintype.card A.plan.Node
noncomputable def terminals (A : Figure) := A.plan.tips.card
def branched (A : Figure) := A.plan.kids A.plan.root ≠ []

@[simp] theorem vertex_order : order vertex=1 := Fintype.card_unit
@[simp] theorem vertex_tips : terminals vertex=1 := by
  have all : vertex.plan.tips = univ := by ext v; rw [Plan.mem_tips]; simp; rfl
  rw [terminals,all,card_univ]; exact vertex_order

@[simp] theorem attach_order (A B : Figure) (p s : Bool) : order (A.attach B p s) = order A+order B :=
  Plan.graft_size _ _

@[simp] theorem attach_branched (A B : Figure) (p s : Bool) : branched (A.attach B p s) :=
  Plan.graft_branch _ _

theorem attach_tips (A B : Figure) (p s : Bool) (branch : branched A) :
    terminals (A.attach B p s) = terminals A+terminals B := by
  have present : A.plan.root ∉ A.plan.tips := fun h => branch ((Plan.mem_tips _ _).mp h)
  change (A.plan.graft B.plan).tips.card = _
  rw [Plan.graft_tips,erase_eq_of_not_mem present]; rfl

theorem start_tips (B : Figure) (p s : Bool) : terminals (vertex.attach B p s) = terminals B := by
  change (vertex.plan.graft B.plan).tips.card = _
  rw [Plan.graft_tips,card_erase_of_mem ((Plan.mem_tips vertex.plan vertex.plan.root).mpr rfl)]
  change terminals vertex - 1 + terminals B = terminals B; rw [vertex_tips]; omega

theorem path_stats (A : Figure) (h : branched A) (n : ℕ) :
    order (path A n) = order A+n ∧ terminals (path A n)=terminals A ∧ branched (path A n) := by
  induction n with
  | zero => exact ⟨rfl,rfl,h⟩
  | succ n ih =>
    simp only [path,up,direct,attach_order,start_tips,vertex_order,attach_branched,ih.1,ih.2.1,and_true]
    omega

theorem first_stats : order firstFork=7 ∧ terminals firstFork=5 ∧ branched firstFork := by
  simp [firstFork,direct,reverseTwo,attach_tips,start_tips]

theorem arm_stats (o : Bool) (s r : ℕ) :
    order (arm o s r) = 11+s+r ∧ terminals (arm o s r)=6 ∧ branched (arm o s r) := by
  have fork := first_stats
  let U := path (up firstFork) s
  obtain ⟨sn,sl,_⟩ := path_stats (up firstFork) (attach_branched _ _ _ _) s
  have u : order U = 8+s := by
    change order (path (up firstFork) s) = _
    rw [sn]; simp [up,direct,fork.1]
  have lu : terminals U = 5 := by
    change terminals (path (up firstFork) s) = _
    rw [sl]; simp [up,direct,start_tips,fork.2.1]
  let T := if o then reverseFork vertex (up U) vertex else up (direct (up U) vertex)
  have mid : order T = 11+s ∧ terminals T=6 ∧ branched T := by
    cases o <;> simp [T,up,direct,reverseFork,attach_tips,start_tips,u,lu] <;> omega
  obtain ⟨n,l,b⟩ := path_stats T mid.2.2 r
  exact ⟨n.trans (by rw [mid.1]),l.trans mid.2.1,b⟩

theorem family_stats (k j c : Tree.Specs) (toJ toC : Bool) :
    let P := family k j c toJ toC
    order P=33+k.extra+j.extra+c.extra ∧ terminals P=18 := by
  obtain ⟨nk,lk,bk⟩ := arm_stats k.outLeaf k.beforeFork k.afterFork
  obtain ⟨nj,lj,bj⟩ := arm_stats j.outLeaf j.beforeFork j.afterFork
  obtain ⟨nc,lc,bc⟩ := arm_stats c.outLeaf c.beforeFork c.afterFork
  cases toJ <;> cases toC <;>
    simp [family,direct,reverseFork,Tree.Specs.extra,attach_tips,bk,bj,bc,nk,nj,nc,lk,lj,lc] <;> omega

/-- All three independent leaf directions, all bridge directions, and six
independent nonnegative subdivision counts. The original orientation is restored. -/
theorem all_three (k j c : Tree.Specs) (toJ toC : Bool) {V : Type} [Fintype V]
    (R : V → V → Prop) (ht : Tournament R)
    (room : 33+k.extra+j.extra+c.extra+17 ≤ Fintype.card V) :
    ∃ z, Copy (family k j c toJ toC).reverseShape V R z := by
  let A := family k j c toJ toC
  have ⟨n,l⟩ := family_stats k j c toJ toC
  change order A = _ at n
  change terminals A = _ at l
  have space : Fintype.card A.plan.Node+A.plan.tips.card ≤ Fintype.card V+1 := by
    change order A + terminals A ≤ _; omega
  let S (u v : V) := R v u
  have law : Tournament S := by intro u v; simpa only [ne_comm] using ht v u
  obtain ⟨f,ok⟩ := A.plan.embed S law space
  have sound := A.covered (fun i j => S (f i) (f j)) (fun x => ok x)
  exact ⟨f A.plan.root,f,rfl,fun i j e => sound j i e⟩

end SumnerLocal.ThreeArmBounds.Figure

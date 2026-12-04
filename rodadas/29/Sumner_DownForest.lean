import Sumner_JointTip

namespace SumnerLocal.ThreeArmBounds
/-- A rooted oriented tree. Joining two disjoint trees adds their single
root-to-root edge, retaining the first root. True means parent to child. -/
inductive Tree
  | vertex
  | join (base child : Tree) (forward : Bool)

namespace Tree
def nodes : Tree → ℕ
  | .vertex => 1
  | .join t u _ => t.nodes + u.nodes

def nontrivial : Tree → Bool
  | .vertex => false
  | .join .. => true

@[simp] theorem join_nontrivial (t u : Tree) (d : Bool) : (join t u d).nontrivial = true := rfl

/-- Underlying leaves other than the root, using that an attached child root
is a new leaf precisely when its whole former tree was a singleton. -/
def leavesBelow : Tree → ℕ
  | .vertex => 0
  | .join t u _ => t.leavesBelow + u.leavesBelow + (if u.nontrivial then 0 else 1)

def children : Tree → ℕ
  | .vertex => 0
  | .join t _ _ => t.children + 1

def leaves (t : Tree) := t.leavesBelow + (if t.children ≤ 1 then 1 else 0)

def source : Tree → Bool
  | .vertex => true
  | .join t _ d => t.source && d

/-- Data of the downward component at the root and the sum over the other
components. A singleton carries one prospective terminal and zero edges. -/
structure Forest where
  edges : ℕ
  terminals : ℕ
  closedCost : ℕ

def Forest.gamma (v : Forest) := v.closedCost + (v.edges + v.terminals - 1)

def downward : Tree → Forest
  | .vertex => ⟨0,1,0⟩
  | .join t u true =>
    let a := downward t
    let b := downward u
    ⟨a.edges, a.terminals, a.closedCost + b.gamma⟩
  | .join t u false =>
    let a := downward t
    let b := downward u
    ⟨a.edges + b.edges + 1,
     (if a.edges = 0 then b.terminals else a.terminals + b.terminals),
     a.closedCost + b.closedCost⟩

/-- Extend the root along a forward path in the dual tree. -/
def liftPath (t : Tree) : ℕ → Tree
  | 0 => t
  | n+1 => .join .vertex (liftPath t n) true

theorem lift_stats (t : Tree) (ht : t.nontrivial = true) (s : ℕ) :
    (liftPath t s).nodes = t.nodes+s ∧ (liftPath t s).nontrivial = true ∧
    (liftPath t s).leavesBelow = t.leavesBelow ∧
    (liftPath t s).downward.gamma = t.downward.gamma := by
  induction s with
  | zero => exact ⟨rfl,ht,rfl,rfl⟩
  | succ s ih =>
    obtain ⟨a,b,c,d⟩ := ih
    refine ⟨?_,rfl,?_,?_⟩
    · change 1+(liftPath t s).nodes = _
      rw [a]; omega
    · change 0+(liftPath t s).leavesBelow+(if (liftPath t s).nontrivial then 0 else 1) = _
      simp [b,c]
    · change 0+(liftPath t s).downward.gamma+(0+1-1) = _
      simpa using d

/-- At the first junction g, the children are p,y. The component at p has
the reversed path z→c→p. The forward children of c are a,b. -/
def firstFork : Tree := .join (.join .vertex
  (.join .vertex (.join (.join (.join .vertex .vertex true) .vertex true) .vertex false) false)
  true) .vertex true

/-- The original edges u1→u2 and u2→tip may be extended independently.
The tree is written with all arrows reversed and is rooted at the final tip. -/
def arm (outLeaf : Bool) (s r : ℕ) : Tree :=
  liftPath (.join (.join .vertex (liftPath (.join .vertex firstFork true) s) true)
    .vertex (!outLeaf)) (r+1)

def weight (b : Bool) : ℕ := if b then 1 else 0

theorem arm_stats (b : Bool) (s r : ℕ) :
    (arm b s r).nodes = 11+s+r ∧ (arm b s r).nontrivial = true ∧
    (arm b s r).leavesBelow = 5 ∧ (arm b s r).children = 1 ∧
    (arm b s r).source = true ∧ (arm b s r).downward = ⟨0,1,2+weight b⟩ := by
  let g := Tree.join .vertex firstFork true
  have inner := lift_stats g (by rfl) s
  change (liftPath g s).nodes = 8+s ∧ _ at inner
  obtain ⟨sz,nt,lf,co⟩ := inner
  change (liftPath g s).leavesBelow = 4 at lf
  change (liftPath g s).downward.gamma = 2 at co
  let u := Tree.join (.join .vertex (liftPath g s) true) .vertex (!b)
  change (Tree.join .vertex (liftPath u r) true).nodes = _ ∧
    (Tree.join .vertex (liftPath u r) true).nontrivial = _ ∧
    (Tree.join .vertex (liftPath u r) true).leavesBelow = _ ∧
    (Tree.join .vertex (liftPath u r) true).children = _ ∧
    (Tree.join .vertex (liftPath u r) true).source = _ ∧
    (Tree.join .vertex (liftPath u r) true).downward = _
  obtain ⟨nr,tr,lr,cr⟩ := lift_stats u (by rfl) r
  refine ⟨?_,rfl,?_,rfl,rfl,?_⟩
  · change 1+(liftPath u r).nodes = _
    rw [nr]; change 1+(1+(liftPath g s).nodes+1+r) = _
    rw [sz]; omega
  · change 0+(liftPath u r).leavesBelow+(if (liftPath u r).nontrivial then 0 else 1) = _
    rw [tr,lr]
    change 0+(0+(liftPath g s).leavesBelow+(if (liftPath g s).nontrivial then 0 else 1)+0+1)+0 = _
    simp [nt,lf]
  · change Forest.mk 0 1 (0+(liftPath u r).downward.gamma) = _
    rw [cr,Nat.zero_add]
    cases b
    · change Forest.mk 0 1 (0+(liftPath g s).downward.gamma+0+(0+1-1)) = _
      rw [co]; rfl
    · change Forest.mk 0 1 (0+(liftPath g s).downward.gamma+0+(1+1-1)) = _
      rw [co]; rfl

/-- K is the central tip, J and C are the two peripheral tips. Directions
refer to the original tree. The displayed chart is rooted at one of its sinks
and its arrows are reversed throughout. -/
def triple (K J C : Tree) (toJ toC : Bool) : Tree :=
  if toJ then .join J (.join K C (!toC)) true
  else if toC then .join C (.join K J true) true
  else .join (.join K J true) C true

structure Specs where
  outLeaf : Bool
  beforeFork : ℕ
  afterFork : ℕ

def Specs.chart (a : Specs) := arm a.outLeaf a.beforeFork a.afterFork
def Specs.extra (a : Specs) := a.beforeFork+a.afterFork

/-- K,J,C keep their respective labels when the root of the chart changes. -/
def family (k j c : Specs) (toJ toC : Bool) :=
  triple k.chart j.chart c.chart toJ toC

theorem family_stats (k j c : Specs) (toJ toC : Bool) :
    let t := family k j c toJ toC
    t.nodes = 33+k.extra+j.extra+c.extra ∧ t.leaves = 15 ∧ t.source = true ∧
    t.downward.gamma = 6+weight k.outLeaf+weight j.outLeaf+weight c.outLeaf+weight (toJ && toC) := by
  obtain ⟨nk,tk,lk,ck,sk,dk⟩ := arm_stats k.outLeaf k.beforeFork k.afterFork
  obtain ⟨nj,tj,lj,cj,sj,dj⟩ := arm_stats j.outLeaf j.beforeFork j.afterFork
  obtain ⟨nc,tc,lc,cc,sc,dc⟩ := arm_stats c.outLeaf c.beforeFork c.afterFork
  generalize hk : arm k.outLeaf k.beforeFork k.afterFork = K at *
  generalize hj : arm j.outLeaf j.beforeFork j.afterFork = J at *
  generalize hc : arm c.outLeaf c.beforeFork c.afterFork = C at *
  dsimp only [family, Specs.chart]
  rw [hk,hj,hc]
  cases toJ <;> cases toC <;>
    simp [triple,Specs.extra,nodes,leaves,leavesBelow,children,source,
      downward,Forest.gamma,nk,nj,nc,tk,tj,tc,lk,lj,lc,ck,cj,cc,sk,sj,sc,dk,dj,dc,weight] <;> omega

theorem length_uniform_cutoff (k j c : Specs) (toJ toC : Bool) :
    let t := family k j c toJ toC
    t.source = true ∧ t.nodes+t.leaves-1+t.downward.gamma ≤ t.nodes+24 := by
  obtain ⟨_,l,src,g⟩ := family_stats k j c toJ toC
  have small (b : Bool) : weight b ≤ 1 := by cases b <;> decide
  have := small k.outLeaf; have := small j.outLeaf; have := small c.outLeaf
  have := small (toJ && toC)
  exact ⟨src,by rw [l,g]; omega⟩
end Tree
end SumnerLocal.ThreeArmBounds

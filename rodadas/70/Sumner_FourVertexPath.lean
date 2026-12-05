import Sumner_BranchJoin

namespace SumnerLocal.ThreeArmBounds.Pivot.FourVertexPath
open MixedBrooms SinkExtension Attachment.Graft
open MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed

abbrev Word := Bool × Bool × Bool
private abbrev Bits := Bool × Bool × Bool × Bool × Bool × Bool

/-- Each bit directs one of the three consecutive edges. -/
def Path (s : Word) (u v : Fin 4) : Prop :=
  (if s.1 then u=0 ∧ v=1 else u=1 ∧ v=0) ∨
  (if s.2.1 then u=1 ∧ v=2 else u=2 ∧ v=1) ∨
  (if s.2.2 then u=2 ∧ v=3 else u=3 ∧ v=2)

private def model (b : Bits) (u v : Fin 4) : Bool :=
  match u.val, v.val with
  | 0, 1 => b.1
  | 1, 0 => !b.1
  | 0, 2 => b.2.1
  | 2, 0 => !b.2.1
  | 0, 3 => b.2.2.1
  | 3, 0 => !b.2.2.1
  | 1, 2 => b.2.2.2.1
  | 2, 1 => !b.2.2.2.1
  | 1, 3 => b.2.2.2.2.1
  | 3, 1 => !b.2.2.2.2.1
  | 2, 3 => b.2.2.2.2.2
  | 3, 2 => !b.2.2.2.2.2
  | _, _ => false

private def check (b : Bits) (s : Word) (a c d e : Fin 4) : Prop :=
  [a,c,d,e].Nodup ∧
  (if s.1 then model b a c else model b c a) = true ∧
  (if s.2.1 then model b c d else model b d c) = true ∧
  (if s.2.2 then model b d e else model b e d) = true

private instance (b : Bits) (s : Word) (a c d e : Fin 4) : Decidable (check b s a c d e) := by
  unfold check; infer_instance

private def permutations : List (Fin 4 × Fin 4 × Fin 4 × Fin 4) :=
  [(0,1,2,3), (0,1,3,2), (0,2,1,3), (0,2,3,1), (0,3,1,2), (0,3,2,1), (1,0,2,3), (1,0,3,2), (1,2,0,3), (1,2,3,0), (1,3,0,2), (1,3,2,0), (2,0,1,3), (2,0,3,1), (2,1,0,3), (2,1,3,0), (2,3,0,1), (2,3,1,0), (3,0,1,2), (3,0,2,1), (3,1,0,2), (3,1,2,0), (3,2,0,1), (3,2,1,0)]

/-- Each row gives a candidate permutation for each of the 64 labelled tournaments. -/
private def choices : List (List Nat) :=
  [
   [0,6,0,8,0,6,0,9,2,2,12,14,2,2,12,15,0,3,0,4,0,3,0,9,3,3,13,13,3,3,16,17,1,7,1,7,1,10,1,11,1,2,1,5,1,2,1,11,4,4,4,4,18,20,18,21,5,5,5,5,19,19,22,23],
   [6,0,18,0,6,0,15,0,6,19,2,2,6,9,2,2,6,0,3,0,4,0,3,0,6,13,3,3,6,9,3,3,7,1,7,1,12,1,15,1,7,1,2,1,5,1,2,1,7,13,7,11,4,4,4,4,7,13,7,8,5,5,5,5],
   [2,2,4,4,2,2,11,6,0,5,0,5,0,17,0,6,8,8,16,6,20,18,13,6,0,5,0,5,0,15,0,6,2,2,4,4,2,2,9,7,10,10,14,12,22,7,19,7,1,3,1,23,1,3,1,7,1,3,1,21,1,3,1,7],
   [14,12,2,2,4,4,2,2,8,0,6,0,5,0,5,0,10,10,6,11,13,13,6,11,8,0,6,0,5,0,5,0,14,12,2,2,4,4,2,2,8,8,16,17,7,9,7,9,10,1,3,1,7,1,3,1,8,1,3,1,7,1,3,1],
   [1,3,1,7,1,3,1,8,1,3,1,7,1,3,1,10,9,7,9,7,17,16,8,8,2,2,4,4,2,2,12,14,0,5,0,5,0,6,0,8,11,6,13,13,11,6,10,10,0,5,0,5,0,6,0,8,2,2,4,4,2,2,12,14],
   [7,1,3,1,21,1,3,1,7,1,3,1,23,1,3,1,7,19,7,22,12,14,10,10,7,9,2,2,4,4,2,2,6,0,15,0,5,0,5,0,6,13,18,20,6,16,8,8,6,0,17,0,5,0,5,0,6,11,2,2,4,4,2,2],
   [5,5,5,5,8,7,13,7,4,4,4,4,11,7,13,7,1,2,1,5,1,2,1,7,1,15,1,12,1,7,1,7,3,3,9,6,3,3,13,6,0,3,0,4,0,3,0,6,2,2,9,6,2,2,19,6,0,15,0,6,0,18,0,6],
   [23,22,19,19,5,5,5,5,21,18,20,18,4,4,4,4,11,1,2,1,5,1,2,1,11,1,10,1,7,1,7,1,17,16,3,3,13,13,3,3,9,0,3,0,4,0,3,0,15,12,2,2,14,12,2,2,9,0,6,0,8,0,6,0]]

private def witness (b : Bits) (s : Word) :=
  let w := s.1.toNat+2*s.2.1.toNat+4*s.2.2.toNat
  let k := b.1.toNat+2*b.2.1.toNat+4*b.2.2.1.toNat+8*b.2.2.2.1.toNat+
    16*b.2.2.2.2.1.toNat+32*b.2.2.2.2.2.toNat
  permutations[(choices[w]!)[k]!]!

set_option maxRecDepth 10000 in
private theorem table : ∀ b : Bits, ∀ s : Word,
    check b s (witness b s).1 (witness b s).2.1 (witness b s).2.2.1 (witness b s).2.2.2 := by decide

/-- Each of the eight oriented paths spans every tournament on four vertices. -/
theorem spanning (R : Fin 4 → Fin 4 → Prop) (ht : Tournament R) (s : Word) :
    ∃ g : Fin 4 ↪ Fin 4, ∀ u v, Path s u v → R (g u) (g v) := by
  classical
  let b : Bits := (decide (R 0 1),decide (R 0 2),decide (R 0 3),
    decide (R 1 2),decide (R 1 3),decide (R 2 3))
  have valid (u v : Fin 4) : model b u v = true → R u v := by
    have four : ∀ j : Fin 4, j=0 ∨ j=1 ∨ j=2 ∨ j=3 := by decide
    rcases four u with rfl|rfl|rfl|rfl <;> rcases four v with rfl|rfl|rfl|rfl <;> simp [model,b]
    all_goals exact fun h => (ht _ _).mpr ⟨by decide,h⟩
  obtain ⟨a,c,d,e,nd,h1,h2,h3⟩ : ∃ a c d e : Fin 4, check b s a c d e :=
    ⟨_,_,_,_,table b s⟩
  let g : Fin 4 ↪ Fin 4 := ⟨[a,c,d,e].get,List.nodup_iff_injective_get.mp nd⟩
  refine ⟨g,?_⟩
  rcases s with ⟨s1,s2,s3⟩
  intro i j h
  rcases h with h|h|h
  · cases s1 <;> obtain ⟨rfl,rfl⟩ := h <;> exact valid _ _ h1
  · cases s2 <;> obtain ⟨rfl,rfl⟩ := h <;> exact valid _ _ h2
  · cases s3 <;> obtain ⟨rfl,rfl⟩ := h <;> exact valid _ _ h3

/-- Retain the graph outside the four leaves, join the chosen path vertex to
the pivot, and replace the four old leaves by the prescribed path. -/
def Replace {X : Type} (D : X → X → Prop) (p : X) (side : Bool) (l : Fin 4 ↪ X)
    (root : Fin 4) (H : Fin 4 → Fin 4 → Prop) (u v : X) : Prop :=
  (D u v ∧ u ∉ Set.range l ∧ v ∉ Set.range l) ∨
  (if side then u=p ∧ v=l root else u=l root ∧ v=p) ∨
  ∃ i j, u=l i ∧ v=l j ∧ H i j

/-- Any four-vertex pattern spanning every four-tournament can replace four
same-side leaves at the original order. The other vertices keep their images. -/
theorem exchange {X : Type} (D : X → X → Prop) (p : X) (side : Bool) (l : Fin 4 ↪ X)
    (out : ∀ i, orient D side p (l i)) (apart : p ∉ Set.range l)
    (root : Fin 4) (H : Fin 4 → Fin 4 → Prop)
    (pattern : ∀ R : Fin 4 → Fin 4 → Prop, Tournament R → Embeds H R)
    {M : ℕ} (bound : Universal D M) : Universal (Replace D p side l root H) M := by
  intro V _ R ht size
  classical
  obtain ⟨f,fa⟩ := bound R ht size
  let z := l.trans f
  obtain ⟨e,ea⟩ := pattern (fun i j => R (z i) (z j)) (tournament_pull ht z.injective)
  let perm : Equiv.Perm (Fin 4) := Equiv.ofBijective e ⟨e.injective,Finite.surjective_of_injective e.injective⟩
  let er := Equiv.ofInjective l l.injective
  let re := perm.extendDomain er
  have onLeaf (i : Fin 4) : re (l i)=l (e i) := perm.extendDomain_apply_image er i
  have off (u : X) (h : u ∉ Set.range l) : re u=u := perm.extendDomain_apply_not_subtype er h
  refine ⟨re.toEmbedding.trans f,?_⟩
  intro i j h
  change R (f (re i)) (f (re j))
  rcases h with ⟨ij,oi,oj⟩|bridge|⟨u,v,rfl,rfl,uv⟩
  · rw [off _ oi,off _ oj]; exact fa _ _ ij
  · cases side <;> obtain ⟨rfl,rfl⟩ := bridge <;> rw [off _ apart,onLeaf] <;> exact fa _ _ (out _)
  · rw [onLeaf,onLeaf]; exact ea u v uv

end SumnerLocal.ThreeArmBounds.Pivot.FourVertexPath

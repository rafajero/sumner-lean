import Sumner_Exchange17

namespace SumnerLocal.ThreeArmBounds.Pivot.LeafHall.Exchange.Example
open Finset
set_option maxRecDepth 16000
set_option maxHeartbeats 16000000

def fromLabel (k : ℕ) (f : State) : Prop := ∀ i : Fin 10, k ≤ i.val → f i=straight i
def lo (k : Fin 7) : Fin 10 := ⟨k.val+1,by omega⟩
def hi (k : Fin 7) : Fin 10 := ⟨k.val+2,by omega⟩

/-- If the suffix from k+2 is fixed, only one site can play k+1. The
last two vertices 8 and 9 thus pin seven earlier vertices in succession. -/
theorem pin_table : ∀ k : Fin 7, ∀ v : Fin 32,
    (∀ i : Fin 10, (lo k).val < i.val → v ≠ straight i) →
    (edge (lo k) (hi k) → Deep v (straight (hi k))) →
    (edge (hi k) (lo k) → Deep (straight (hi k)) v) → v=straight (lo k) := by decide

theorem pin_step {f : State} (legal : Legal Deep f) (k : Fin 7)
    (suffix : fromLabel (k.val+2) f) : fromLabel (k.val+1) f := by
  have top := suffix (hi k) (by exact le_rfl)
  have forced : f (lo k)=straight (lo k) := by
    apply pin_table k
    · intro i h eq
      have fix := suffix i (by change k.val+1 < i.val at h; omega)
      have clash := legal.1 (eq.trans fix.symm)
      have := congrArg Fin.val clash
      omega
    · intro e; simpa only [← top] using legal.2 _ _ e
    · intro e; simpa only [← top] using legal.2 _ _ e
  intro i h
  by_cases more : k.val+2 ≤ i.val
  · exact suffix i more
  · have eq : i=lo k := Fin.ext (by change i.val=k.val+1; omega)
    simpa only [eq] using forced

def tags : Fin 4 → Fin 32 := table [0,10,11,12]
def shape (t : Fin 4) (i : Fin 10) : Fin 32 := if i=0 then tags t else straight i
def InBlock (f : State) : Prop := ∃ t, f=shape t

theorem from_eight {f : State} (legal : Legal Deep f) (s8 : fromLabel 8 f) : InBlock f := by
  have s7 := pin_step legal 6 s8
  have s6 := pin_step legal 5 s7
  have s5 := pin_step legal 4 s6
  have s4 := pin_step legal 3 s5
  have s3 := pin_step legal 2 s4
  have s2 := pin_step legal 1 s3
  have s1 := pin_step legal 0 s2
  have eq1 := s1 1 (by decide)
  have arc := legal.2 0 1 (by decide)
  rw [eq1] at arc
  have rootTable : ∀ v : Fin 32, (∀ i : Fin 10, 1≤i.val → v≠straight i) →
      Deep v (straight 1) → ∃ t, v=tags t := by decide
  obtain ⟨t,eq⟩ := rootTable (f 0) (by
    intro i h hit
    have same : (0 : Fin 10)=i := legal.1 (hit.trans (s1 i h).symm)
    subst i; exact (by decide : ¬1≤(0 : Fin 10).val) h) arc
  refine ⟨t,?_⟩
  funext i
  by_cases zero : i=0
  · subst i; simpa [shape] using eq
  · have pos : 1≤i.val := by
      by_contra! hn
      exact zero (Fin.ext (by change i.val=0; omega))
    simpa only [shape,if_neg zero] using s1 i pos

/-- Only the first label can vary in this component. After any single
legal move the last two labels still occupy 8 and 9. -/
theorem last_two_table : ∀ t : Fin 4, ∀ j : Fin 10, ∀ v : Fin 32, 8 ≤ j.val →
    (∀ i : Fin 10, i ≠ j → v ≠ shape t i) →
    (∀ i : Fin 10, i ≠ j → edge i j → Deep (shape t i) v) →
    (∀ i : Fin 10, i ≠ j → edge j i → Deep v (shape t i)) → v=straight j := by decide

def OneMove (f g : State) : Prop := Legal Deep g ∧ ∃ j, ∀ i, i ≠ j → g i=f i

theorem stable_single {f g : State} (old : InBlock f) (step : OneMove f g) : InBlock g := by
  obtain ⟨t,rfl⟩ := old
  obtain ⟨legal,j,kept⟩ := step
  apply from_eight legal
  intro i eight
  by_cases moved : i=j
  · subst i
    apply last_two_table t j (g j) eight
    · intro h hj eq
      exact hj (legal.1 (eq.trans (kept h hj).symm)).symm
    · intro h hj arc; rw [← kept h hj]; exact legal.2 _ _ arc
    · intro h hj arc; rw [← kept h hj]; exact legal.2 _ _ arc
  · rw [kept i moved]
    have ne : i≠0 := by rintro rfl; exact (by decide : ¬8≤(0:Fin 10).val) eight
    simp [shape,ne]

theorem block_upper (f : State) (block : InBlock f) : rank (pools Deep f) ≤ 5 := by
  obtain ⟨t,rfl⟩ := block
  let E : Finset (Fin 7) := {5,6}
  let W (t : Fin 4) : Finset (Fin 32) := ({0,10,11,12} : Finset (Fin 32)).erase (tags t)
  have allowed : ∀ t i, i ∉ E → ∀ v, fits Deep (shape t) i v → v ∈ W t := by decide
  have small : ∀ t, (W t).card+E.card ≤ 5 := by decide
  exact (cover_bound _ E (W t) (fun i hi v hv => allowed t i hi v ((in_pool _ _ _ _).mp hv))).trans (small t)

theorem anchored_upper (f : State) (legal : Legal Deep f) (a8 : f 8=8) (a9 : f 9=9) :
    rank (pools Deep f) ≤ 5 := by
  apply block_upper _ (from_eight legal ?_)
  intro i h
  have which : i=8 ∨ i=9 := by
    by_cases eight : i.val=8
    · exact Or.inl (Fin.ext eight)
    · exact Or.inr (Fin.ext (by change i.val=9; omega))
  rcases which with rfl|rfl
  · exact a8
  · exact a9

/-- Even decreases in the matching size and arbitrarily many one-site
reconfigurations cannot leave this component. The initial score five is sharp. -/
theorem single_walk_upper {f : State} (walk : Relation.ReflTransGen OneMove straight f) :
    rank (pools Deep f) ≤ 5 := by
  apply block_upper
  have start : InBlock straight := by
    refine ⟨0,?_⟩
    funext i; by_cases hi : i=0
    · subst i; decide
    · simp [shape,hi]
  induction walk with
  | refl => exact start
  | tail _ step ih => exact stable_single ih step

end SumnerLocal.ThreeArmBounds.Pivot.LeafHall.Exchange.Example

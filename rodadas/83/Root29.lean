import DrossHavetH2

namespace SumnerRound83.Root29
open SimpleGraph Digraph SumnerUniversalTournamentConjecture
open Finset
set_option maxHeartbeats 12000000
set_option maxRecDepth 48000

abbrev W := Fin 17
def arcs : List (W × W) :=
  [(1,0),(2,1),(2,3),(3,4),(5,4),(6,5),(6,7),(7,8),(0,9),(0,10),(11,0),(12,2),(13,6),(8,14),(8,15),(16,8)]
def D : Digraph W := ⟨fun i j => (i,j) ∈ arcs⟩
instance : DecidableRel D.Adj := fun _ _ => inferInstanceAs (Decidable (_ ∈ arcs))
def T : SimpleGraph W where
  Adj i j := D.Adj i j ∨ D.Adj j i
  symm := ⟨fun _ _ e => e.symm⟩
  loopless := ⟨by decide⟩
instance : DecidableRel T.Adj := fun _ _ => inferInstanceAs (Decidable (_ ∨ _))
theorem orientation : D.IsOrientation T := by
  constructor
  · exact fun _ _ h => Or.inl h
  · decide

def level (v : W) : ℕ := ([3,2,1,2,3,4,5,6,7,4,4,4,0,6,8,8,8]:List ℕ)[v.val]!
def parent (v : W) : W := ([1,2,12,2,3,4,5,6,7,0,0,0,12,6,8,8,8]:List W)[v.val]!
private theorem toward : ∀ v : W, v≠12 → T.Adj (parent v) v ∧ level (parent v)+1=level v := by decide
private theorem lipschitz : ∀ x y : W, T.Adj x y → level x≤level y+1 := by decide

private theorem paths (v : W) : ∃ p : T.Walk v 12, p.length=level v := by
  generalize e : level v=n
  induction n using Nat.strong_induction_on generalizing v with
  | h n ih =>
    by_cases hv : v=12
    · subst v
      exact ⟨.nil,by simpa [level] using e⟩
    · obtain ⟨edge,step⟩ := toward v hv
      obtain ⟨p,hp⟩ := ih (level (parent v)) (by omega) (parent v) rfl
      exact ⟨.cons edge.symm p,by simp [hp,step,e]⟩

theorem distance (v : W) : T.dist 12 v=level v := by
  rw [T.dist_comm]
  obtain ⟨path,len⟩ := paths v
  have lower {x y : W} (p : T.Walk x y) : level x≤level y+p.length := by
    induction p with
    | nil => simp
    | cons e p ih =>
      have h := lipschitz _ _ e
      simp only [SimpleGraph.Walk.length_cons]
      omega
  obtain ⟨p,hp⟩ := (show T.Reachable v 12 from ⟨path⟩).exists_walk_length_eq_dist
  have h := lower p
  have zr : level 12=0 := rfl
  rw [zr,zero_add,hp] at h
  exact le_antisymm (len ▸ T.dist_le path) h

theorem tree : T.IsTree := by
  apply (SimpleGraph.isTree_iff_connected_and_card).mpr
  refine ⟨⟨fun x y => ⟨(paths x).choose.append (paths y).choose.reverse⟩⟩,?_⟩
  rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card]
  decide

def Up (x y : W) := D.Adj x y ∧ level y<level x
instance : DecidableRel Up := fun _ _ => inferInstanceAs (Decidable (_ ∧ _))
def Closed (x y : W) := x=y ∨ (x,y) ∈ ([(11,0),(5,4),(6,5),(6,4),(13,6),(13,5),(13,4),(16,8)] : List (W×W))
instance : DecidableRel Closed := fun _ _ => inferInstanceAs (Decidable (_ ∨ _))
theorem reaches (x y : W) : Relation.ReflTransGen Up x y ↔ Closed x y := by
  constructor
  · intro p
    induction p with
    | refl => exact Or.inl rfl
    | tail _ step ih =>
      exact (by decide : ∀ i j k : W, Closed i j → Up j k → Closed i k) _ _ _ ih step
  · intro h
    have span : ∀ i j : W, Closed i j → i=j ∨ Up i j ∨ ∃ z, Up i z ∧ (Up z j ∨ ∃ w, Up z w ∧ Up w j) := by decide
    rcases span x y h with rfl|e|⟨z,e,f|⟨w,f,g⟩⟩
    · exact .refl
    · exact Relation.ReflTransGen.single e
    · exact (Relation.ReflTransGen.single e).tail f
    · exact ((Relation.ReflTransGen.single e).tail f).tail g

theorem leaf_count : (univ.filter (fun w : W => (univ.filter (fun z => D.Adj w z ∨ D.Adj z w)).card=1)).card=8 := by decide

theorem cost_five :
    (∑ c ∈ univ.filter (fun c : W => (∃ x, Up x c) ∧ (∀ p, ¬ Up c p)),
      ((univ.filter (fun w : W => Closed w c)).card +
       ((univ.filter (fun w : W => Closed w c)).filter (fun w => ∀ x, ¬ Up x w)).card-2))=5 := by decide

/-- Direct instantiation of @iskamag's published helper on the entire tree. -/
theorem embeds29 {V : Type} [Fintype V] [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj]
    (hG : G.IsTournament) (room : 29≤Fintype.card V) : Embeds D G := by
  classical
  apply ProofWork.DrossHavetStep.dross_havet_embed_of_exists_gamma_le (n:=17) (by decide) D rfl tree orientation G hG 5
  · rw [leaf_count]; omega
  · refine ⟨12,Or.inl ?_⟩
    simp_rw [distance]
    change (∑ c ∈ univ.filter (fun c : W => (∃ x, Up x c) ∧ (∀ p, ¬ Up c p)),
      ((univ.filter (fun w : W => Relation.ReflTransGen Up w c)).card +
       ((univ.filter (fun w : W => Relation.ReflTransGen Up w c)).filter (fun w => ∀ x, ¬ Up x w)).card-2))≤5
    simp_rw [reaches]
    exact cost_five.le

#print axioms tree
#print axioms distance
#print axioms cost_five
#print axioms embeds29
end SumnerRound83.Root29

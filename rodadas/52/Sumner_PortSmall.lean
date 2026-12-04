import Sumner_PivotPieces

namespace SumnerLocal.ThreeArmBounds.PortSmall
open MixedBrooms SinkExtension

/-- Extend a list of known directed arcs, considering both directions of each
additional unordered pair. Other host arcs may be ignored. -/
def completions {M} (H : Pivot.Edges M) : Pivot.Edges M → List (Pivot.Edges M)
  | [] => [H]
  | e::tail => completions (e::H) tail ++ completions (e.swap::H) tail

private theorem branch {M V} (R : V → V → Prop) (ht : Tournament R) (g : Fin M ↪ V)
    (H extra : Pivot.Edges M) (good : ∀ e∈H,R (g e.1) (g e.2))
    (different : ∀ e∈extra,e.1≠e.2) :
    ∃ K∈completions H extra,∀ e∈K,R (g e.1) (g e.2) := by
  induction extra generalizing H with
  | nil => exact ⟨H,by simp [completions],good⟩
  | cons a tail ih =>
    have rest : ∀ e∈tail,e.1≠e.2 := fun e h => different e (List.mem_cons_of_mem _ h)
    by_cases ab : R (g a.1) (g a.2)
    · obtain ⟨K,hK,edges⟩ := ih (a::H) (by intro e he; rcases List.mem_cons.mp he with rfl|old; exact ab; exact good _ old) rest
      exact ⟨K,List.mem_append_left _ hK,edges⟩
    · have ba := (ht (g a.2) (g a.1)).mpr ⟨fun eq => different a (by simp) (g.injective eq).symm,ab⟩
      obtain ⟨K,hK,edges⟩ := ih (a.swap::H) (by intro e he; rcases List.mem_cons.mp he with rfl|old; exact ba; exact good _ old) rest
      exact ⟨K,List.mem_append_right _ hK,edges⟩

def check {n M} (G : Pivot.Edges n) (H : Pivot.Edges M) (f : Fin n → Fin M) : Bool :=
  decide (Function.Injective f) && G.all (fun e => decide (Pivot.edge H (f e.1) (f e.2)))

/-- The spanning directed path fixes M-1 arcs. All remaining branches used
in a certificate are checked by finite lists of explicit labelled maps. -/
theorem certified {n M} (G : Pivot.Edges n) (base extra : Pivot.Edges M)
    (maps : List (Fin n → Fin M)) (forward : ∀ e∈base,e.1.val+1=e.2.val)
    (different : ∀ e∈extra,e.1≠e.2)
    (valid : (completions base extra).all (fun H => maps.any (check G H))=true) :
    Universal (Pivot.edge G) M := by
  intro V _ R ht room
  obtain ⟨g,path⟩ := Pivot.line M R ht room
  obtain ⟨H,mem,arcs⟩ := branch R ht g base extra (fun e he => path _ _ (forward e he)) different
  obtain ⟨f,_,ok⟩ := List.any_eq_true.mp (List.all_eq_true.mp valid H mem)
  simp only [check,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨inj,edges⟩ := ok
  exact ⟨(⟨f,inj⟩ : Fin n ↪ Fin M).trans g,fun i j h =>
    arcs _ (of_decide_eq_true (List.all_eq_true.mp edges (i,j) h))⟩

end SumnerLocal.ThreeArmBounds.PortSmall

import Sumner_DoubleSites
import Sumner_DoubleProfile

namespace SumnerLocal.ThreeArmBounds.Pivot.LeafHall.Exchange.Forced17
open Finset MixedBrooms.Attachment.Graft
set_option maxRecDepth 30000
set_option maxHeartbeats 24000000

/-- Reverse only the twenty arcs from host vertex 1 to sites 12..31. -/
def Twin (u v : Fin 32) : Prop :=
  if u=1 ∧ 12≤v.val then False else if v=1 ∧ 12≤u.val then True else Host u v
instance : DecidableRel Twin := fun u v => by unfold Twin; infer_instance
def FitsTwin (h : Fin 17 → Fin 32) := ∀ i j, Tree i j → Twin (h i) (h j)

theorem twin_tournament : ∀ u v : Fin 32, Twin u v ↔ u≠v ∧ ¬Twin v u := by decide
theorem twin_nonregular : (univ.filter (Twin 0)).card=6 ∧
    (univ.filter (Twin 0)).card≠17-1 ∧ (univ.filter (Twin 0)).card≠17-2 := by decide
theorem twin_robust_cut (S U : Finset (Fin 32)) (small : S.card≤1) (dis : Disjoint S U)
    (inside : U.Nonempty) (proper : S∪U≠univ) :
    ∃ u∈U, ∃ v, v∉S ∧ v∉U ∧ Twin v u :=
  cut_of_route Twin (by decide) S U small dis inside proper

theorem twin_start_legal : ∀ i j, Tree (coreLabel i) (coreLabel j) → Twin (start i) (start j) := by decide

/-- Each individual leaf has exactly the same candidates for BOTH hosts, for
every free set, not just the original placement. -/
theorem same_candidates (U : Finset (Fin 32)) (l : Fin 8) :
    candidates Twin U (sign l) (start (parent l)) = candidates Host U (sign l) (start (parent l)) := by
  ext w
  rw [mem_candidates,mem_candidates]
  exact and_congr_right (fun _ =>
    (by unfold orient; decide : ∀ i : Fin 8, ∀ v : Fin 32,
      orient Twin (sign i) (start (parent i)) v ↔ orient Host (sign i) (start (parent i)) v) l w)

/-- The two leaf boards agree on every core that fixes the four parent images,
including cores that fail the oriented-edge test. -/
theorem same_boards (g : Fin 9 ↪ Fin 32) (p : Pinned g) :
    board Twin parent sign g=board Host parent sign g := by
  funext l
  have pin := p (parent l) ((leaf_model.2 _).mpr ⟨l,rfl⟩)
  simp only [board,pin]
  exact same_candidates _ _

private noncomputable def treePins : Finset (Fin 17) := {0,2,6,8}
private noncomputable def sitePins : Finset (Fin 32) := {0,2,6,8}

/-- A pinned copy for the modified host would also be a copy for the original.
For each non-parent edge its source has to be a neighbour of pinned vertex 2 or 6. -/
private theorem original_of_twin (h : Fin 17 ↪ Fin 32) (ok : FitsTwin h) (p : Pinned (restrictCore h)) :
    Full h := by
  have p₀ : h 0=0 := p 0 (by decide)
  have p₂ : h 2=2 := p 2 (by decide)
  have p₆ : h 6=6 := p 6 (by decide)
  have p₈ : h 8=8 := p 8 (by decide)
  have pinSites (i : Fin 17) (hi : i∈treePins) : h i∈sitePins := by
    rcases (by decide : ∀ u∈treePins, u=0 ∨ u=2 ∨ u=6 ∨ u=8) i hi with rfl|rfl|rfl|rfl
    · exact p₀ ▸ (by decide : (0 : Fin 32)∈sitePins)
    · exact p₂ ▸ (by decide : (2 : Fin 32)∈sitePins)
    · exact p₆ ▸ (by decide : (6 : Fin 32)∈sitePins)
    · exact p₈ ▸ (by decide : (8 : Fin 32)∈sitePins)
  have left := (by decide : ∀ v : Fin 32, Twin 2 v → v.val<12) _ (p₂ ▸ ok 2 3 (by decide))
  have right := (by decide : ∀ v : Fin 32, Twin 6 v → v.val<12) _ (p₆ ▸ ok 6 5 (by decide))
  intro i j arc
  apply (by decide : ∀ a b : Fin 32, a∈sitePins ∨ b∈sitePins ∨ a.val<12 → Twin a b → Host a b) _ _ _ (ok _ _ arc)
  rcases (by decide : ∀ a b, Tree a b → a∈treePins ∨ b∈treePins ∨ a=3 ∨ a=5) _ _ arc with hi|hj|rfl|rfl
  · exact Or.inl (pinSites _ hi)
  · exact Or.inr (Or.inl (pinSites _ hj))
  · exact Or.inr (Or.inr left)
  · exact Or.inr (Or.inr right)

/-- No full embedding preserves the four parent images. There is no restriction
on endpoints, on the number of sites that change, on cycles, or on the leaf assignment. -/
theorem no_pinned_copy : ¬∃ h : Fin 17 ↪ Fin 32, FitsTwin h ∧ Pinned (restrictCore h) := by
  rintro ⟨h,ok,p⟩
  obtain ⟨hz,shape⟩ := forced_layout h (original_of_twin h ok p) p
  have one : h 3=1 := shape 3
  have bad : Twin 1 (h 4) := one ▸ ok 3 4 (by decide)
  exact (by decide : ∀ v : Fin 32, 12≤v.val → ¬Twin 1 v) _ hz bad

def unpinZero : Fin 17 ↪ Fin 32 :=
  ⟨fun i => ([9,1,2,3,4,5,6,7,8,12,13,0,14,15,10,11,16] : List (Fin 32)).get! i.val,by decide⟩

/-- Moving parent 0 to 9 suffices, while every other core label stays put.
Together with no_pinned_copy this gives the exact minimum of one moved parent. -/
theorem one_parent_suffices : FitsTwin unpinZero ∧ unpinZero 0=9 ∧
    ∀ i : Fin 9, i≠0 → restrictCore unpinZero i=start i := by unfold FitsTwin; decide

end SumnerLocal.ThreeArmBounds.Pivot.LeafHall.Exchange.Forced17

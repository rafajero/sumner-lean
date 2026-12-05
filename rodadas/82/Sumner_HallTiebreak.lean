import Sumner_OneParentChain
import Sumner_MaximalExchange

namespace SumnerLocal.ThreeArmBounds.Pivot.LeafHall.Exchange.HallTiebreak
open Finset CriticalColumns
open scoped Classical
variable {L V : Type} [Fintype L]

/-- At unchanged rank, enlarging rows makes every new extremal subset an old one. -/
theorem tight_before {t u : L → Finset V} (wide : ∀ i, t i⊆u i) (level : rank u=rank t)
    {J : Finset L} (after : Tight u J) : Tight t J := by
  have size : (J.biUnion t).card≤(J.biUnion u).card := card_le_card (SingleRow.neighbors_mono wide J)
  have low := hall_bound t J
  unfold Tight at after ⊢
  rw [level] at after
  omega

theorem largest_subset {t u : L → Finset V} (wide : ∀ i, t i⊆u i) (level : rank u=rank t) :
    largest u⊆largest t := (largest_spec t).2 _ (tight_before wide level (largest_spec u).1)

/-- With rowwise inclusion and unchanged rank, a tie is broken precisely when a
leaf in the old largest deficient set sees a site outside its old neighbourhood. -/
theorem shrink_iff {t u : L → Finset V} (wide : ∀ i, t i⊆u i) (level : rank u=rank t) :
    (largest u).card<(largest t).card ↔ ∃ l∈largest t, ∃ y∈u l, y∉forced t := by
  classical
  let J := largest t
  have sub := largest_subset wide level
  have eq_if (small : J.biUnion u⊆forced t) : largest u=J := by
    have eq := Subset.antisymm small (SingleRow.neighbors_mono wide J)
    have tight := (largest_spec t).1
    change (forced t).card+Fintype.card L=J.card+rank t at tight
    have now : Tight u J := by unfold Tight; rw [eq,level]; exact tight
    exact Subset.antisymm sub ((largest_spec u).2 J now)
  constructor
  · intro smaller
    by_contra! none
    have small : J.biUnion u⊆forced t := by
      intro y hy; obtain ⟨l,hl,edge⟩ := mem_biUnion.mp hy
      exact none l hl y edge
    exact (Nat.ne_of_lt smaller) (congrArg Finset.card (eq_if small))
  · rintro ⟨l,hl,y,hy,out⟩
    by_contra! large
    have same : largest u=largest t := eq_of_subset_of_card_le sub large
    have now := (largest_spec u).1
    rw [same] at now
    have then_ := (largest_spec t).1
    unfold Tight at now then_
    rw [level] at now
    have neigs : (largest t).biUnion t=(largest t).biUnion u :=
      eq_of_subset_of_card_le (SingleRow.neighbors_mono (t:=t) (u:=u) wide (largest t)) (by omega)
    apply out
    change y∈(largest t).biUnion t
    rw [neigs]
    exact mem_biUnion.mpr ⟨l,hl,hy⟩

/-- If the other leaves alone attain the same rank, replacing one exceptional
row without increasing rank leaves the entire canonical extremal set unchanged. -/
theorem trapped_row {t : L → Finset V} {a : L} (empty : t a=∅) (A : Finset V)
    (blocked : A⊆forced t) : rank (SingleRow.write t a A)=rank t ∧
      largest (SingleRow.write t a A)=largest t := by
  let u := SingleRow.write t a A
  have wide : ∀ i, t i⊆u i := SingleRow.incl_write empty A
  have level : rank u=rank t := Nat.le_antisymm ((SingleRow.blocked_iff empty A).mpr blocked)
    (SingleRow.rank_mono wide)
  refine ⟨level,eq_of_subset_of_card_le (largest_subset wide level) (Nat.le_of_not_gt ?_)⟩
  intro smaller
  obtain ⟨l,hl,y,hy,out⟩ := (shrink_iff wide level).mp smaller
  by_cases e : l=a
  · exact out (blocked (by simpa [u,SingleRow.write,e] using hy))
  · exact out (mem_biUnion.mpr ⟨l,hl,by simpa [u,SingleRow.write,e] using hy⟩)

variable {H : Type} [Fintype H] [Fintype V]

/-- Among global rank maximizers, the cardinality of the largest extremal leaf
set has a minimum. It compares the actual boards of fully legal cores. -/
theorem exists_best (D : H → H → Prop) (R : V → V → Prop) (p : L → H) (s : L → Bool)
    (f₀ : H ↪ V) (legal₀ : TerminalPair.Legal D R f₀) :
    ∃ f : H ↪ V, TerminalPair.Legal D R f ∧
      ∀ g : H ↪ V, TerminalPair.Legal D R g →
        rank (board R p s g)≤rank (board R p s f) ∧
        (rank (board R p s g)=rank (board R p s f) →
          (largest (board R p s f)).card≤(largest (board R p s g)).card) := by
  classical
  obtain ⟨m,legal,maximum⟩ := exists_maximizer D R p s f₀ legal₀
  let C := univ.filter (fun g : H ↪ V => TerminalPair.Legal D R g ∧ rank (board R p s g)=rank (board R p s m))
  have mem (g : H ↪ V) : g∈C ↔ TerminalPair.Legal D R g ∧ rank (board R p s g)=rank (board R p s m) := by simp [C]
  obtain ⟨f,hf,best⟩ := exists_min_image C (fun g => (largest (board R p s g)).card) ⟨m,(mem m).mpr ⟨legal,rfl⟩⟩
  obtain ⟨lf,eq⟩ := (mem f).mp hf
  exact ⟨f,lf,fun g lg => ⟨(maximum g lg).trans_eq eq.symm,fun lev => best g ((mem g).mpr ⟨lg,lev.trans eq⟩)⟩⟩

/-- A legal rowwise widening at a lexicographic optimum cannot expose a new
site to any leaf of its largest extremal set. -/
theorem no_new_site {t u : L → Finset V} (wide : ∀ i, t i⊆u i)
    (maximal : rank u≤rank t) (minimal : rank u=rank t → (largest t).card≤(largest u).card) :
    ∀ l∈largest t, u l⊆forced t := by
  have level := Nat.le_antisymm maximal (SingleRow.rank_mono wide)
  intro l hl y hy
  by_contra out
  exact Nat.not_lt_of_ge (minimal level) ((shrink_iff wide level).mpr ⟨l,hl,y,hy,out⟩)

end SumnerLocal.ThreeArmBounds.Pivot.LeafHall.Exchange.HallTiebreak

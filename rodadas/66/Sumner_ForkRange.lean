import Sumner_ThreeFork

namespace SumnerLocal.ThreeArmBounds.Pivot.ThreeFork
open Finset MixedBrooms SinkExtension LeafTransfer Attachment.Graft
open MixedBrooms.Attachment.Turn.Labels
open MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed
open PendantPivot

private theorem join {W V : Type} [DecidableEq W] {R : V → V → Prop} {F : W → W → Prop}
    {x : W} {t : ℕ} {s : Bool} (f : Option W ⊕ Fin t ↪ V) (g : Fin 3 ↪ V)
    (fa : ∀ i j,Forward F {x} t i j → R (f i) (f j)) (sep : ∀ i j,f i≠g j)
    (gp : R (g 0) (f (.inl none))) (ga : ∀ i j,Tips s i j → R (g i) (g j)) :
    Embeds (Proto F x t s) R := by
  refine ⟨combine f g sep,?_⟩
  rintro (i|i) (j|j) h
  · exact fa _ _ h
  · exact h.elim
  · obtain ⟨rfl,rfl⟩ := h; exact gp
  · exact ga _ _ h

/-- The branch and all forward leaves can be placed after the fork is fixed. -/
private theorem forward_in {W V : Type} [Fintype W] [DecidableEq W] [Fintype V]
    {F : W → W → Prop} {B t : ℕ} (forest : Universal F B) (x : W) {s : Bool}
    (R : V → V → Prop) (law : Tournament R) (p : V) (g : Fin 3 ↪ V)
    (apart : ∀ i,g i≠p) (gp : R (g 0) p) (ga : ∀ i j,Tips s i j → R (g i) (g j))
    (S : Finset V) (out : ∀ v∈S,R p v) (sep : ∀ i,g i∉S)
    (size : max B (Fintype.card W+t)≤S.card) : Embeds (Proto F x t s) R := by
  have pack : Universal (ForestBudget.Split F (Empty (Fin t))) (max B (Fintype.card W+t)) := by
    apply ForestBudget.pack (by exact @forest)
    simpa only [Fintype.card_fin] using @empty_bound (Fin t) _
  obtain ⟨k,ka⟩ := pack _ (tournament_pull law
    (Subtype.val_injective : Function.Injective (Subtype.val : (↑S : Type) → V)))
    (by rwa [Fintype.card_coe])
  let h := k.trans (Function.Embedding.subtype _)
  have hs (i) : h i ∈ S := (k i).property
  let e : Option W ⊕ Fin t ↪ V := ⟨fun v => match v with
    | .inl none => p | .inl (some w) => h (.inl w) | .inr i => h (.inr i),by
      rintro ((_ | a) | a) ((_ | b) | b) eq
      all_goals first | rfl | exact False.elim (((law _ _).mp (out _ (hs _))).1 eq) |
        exact False.elim (((law _ _).mp (out _ (hs _))).1 eq.symm) |
        simpa using h.injective eq⟩
  apply join e g _ _ gp ga
  · rintro ((_ | i) | i) ((_ | j) | j) a
    all_goals first | exact ka _ _ a | exact out _ (hs _) | exact a.elim |
      solve | simp [Forward,LeafTransfer.Add,Trunk] at a
  · rintro ((_ | w) | j) i eq
    · exact apart i eq.symm
    all_goals exact sep i (eq ▸ hs _)

private theorem restore {W V : Type} [Fintype W] [DecidableEq W] [Fintype V]
    {F : W → W → Prop} {x : W} {t : ℕ} (s : Bool) (R : V → V → Prop) (law : Tournament R)
    (f : Option W ⊕ Fin t ↪ V) (fa : ∀ i j,Forward F {x} t i j → R (f i) (f j))
    (room : 4+(Fintype.card W-1)≤(nb (rev R) (f (.inl none))).card) :
    Embeds (Proto F x t s) R := by
  classical
  let p := f (.inl none)
  let old : W ↪ V := ⟨fun w => f (.inl (some w)),fun _ _ e => Option.some.inj (Sum.inl.inj (f.injective e))⟩
  let used := (univ.erase x).map old
  let pool := nb (rev R) p
  have usedCard : used.card=Fintype.card W-1 := by simp [used]
  obtain ⟨g,insideG,ga⟩ := inside R law (pool\used) s (by
    have := le_card_sdiff used pool
    change 4+(Fintype.card W-1)≤pool.card at room; omega)
  have atG (i) := mem_sdiff.mp (insideG i)
  have before (i) : R (g i) p := (mem_nb (rev R) _ _).mp (atG i).1
  apply join f g fa _ (before 0) ga
  rintro ((_ | w) | j) i eq
  · exact ((law _ _).mp (before i)).1 eq.symm
  · by_cases hx : w=x
    · subst w
      have px := fa (.inl none) (.inl (some x)) (by exact mem_singleton_self x)
      exact ((law _ _).mp (before i)).2 (eq ▸ px)
    · exact (atG i).2 (mem_map.mpr ⟨w,mem_erase.mpr ⟨hx,mem_univ _⟩,eq⟩)
  · have px := fa (.inl none) (.inr j) ⟨rfl,rfl⟩
    exact ((law _ _).mp (before i)).2 (eq ▸ px)

/-- The ordinary Sumner bound after a finite initial window. The old branch
has twelve vertices, one marked root, and an independent growth count t. -/
theorem tail (F : Fin 12 → Fin 12 → Prop) (x : Fin 12) (s : Bool) (B t : ℕ)
    (forest : Universal F B) (cap : B≤22) (room : B≤15+2*t)
    (short : 12+t<B → Universal (Forward F {x} t) (25+2*t)) :
    Universal (Proto F x t s) (30+2*t) := by
  classical
  apply of_exact
  intro R law
  let M := 30+2*t
  let bad : Finset (Fin M) := univ.filter (fun v => (nb (rev R) v).card<4)
  have total (v : Fin M) := RootDegrees.degree_total R law v
  simp only [Fintype.card_fin] at total
  have direct (v : Fin M) (hi : 4≤(nb (rev R) v).card) (ho : max B (12+t)≤(nb R v).card) :
      Embeds (Proto F x t s) R := by
    obtain ⟨g,gs,ga⟩ := inside R law (nb (rev R) v) s hi
    have before (i) : R (g i) v := (mem_nb (rev R) _ _).mp (gs i)
    apply forward_in (by exact @forest) x R law v g (fun i => ((law _ _).mp (before i)).1)
      (before 0) ga (nb R v) (fun w h => (mem_nb R v w).mp h)
      (fun i h => ((law _ _).mp (before i)).2 ((mem_nb R v _).mp h))
    simpa only [Fintype.card_fin] using ho
  by_cases many : 6≤bad.card
  · obtain ⟨v,hv,g,located,gp,ga⟩ := little R law bad s many
    let used := univ.map g
    let pool := nb R v
    have usedCard : used.card=3 := by simp [used]
    apply forward_in (by exact @forest) x R law v g (fun i => (located i).2) gp ga
      (pool\used) (fun w h => (mem_nb R v w).mp (mem_sdiff.mp h).1)
      (fun i h => (mem_sdiff.mp h).2 (mem_map.mpr ⟨i,mem_univ _,rfl⟩))
    have hi := (mem_filter.mp hv).2
    have deg := total v
    have spare := le_card_sdiff used pool
    change pool.card+(nb (rev R) v).card+1=M at deg
    rw [Fintype.card_fin]
    dsimp [M] at deg; omega
  · have big : 25+2*t≤badᶜ.card := by
      rw [card_compl,Fintype.card_fin]; have h := bad.card_le_univ
      rw [Fintype.card_fin] at h; dsimp [M] at *; omega
    have hi (v : Fin M) (mem : v∈badᶜ) : 4≤(nb (rev R) v).card := by
      by_contra! small; exact (mem_compl.mp mem) (mem_filter.mpr ⟨mem_univ _,small⟩)
    by_cases fits : B≤12+t
    · obtain ⟨v,hv,_,ho⟩ := Attachment.degrees_on R law badᶜ 0 (12+t) (by omega)
      apply direct v (hi v hv)
      rw [max_eq_right fits]
      change 12+t≤(badᶜ.filter (R v)).card at ho
      exact ho.trans (card_le_card (fun w hw => (mem_nb R v w).mpr (mem_filter.mp hw).2))
    · obtain ⟨f,fa⟩ := short (by omega) _ (tournament_pull law
        (Subtype.val_injective : Function.Injective (Subtype.val : (↑badᶜ : Type) → Fin M)))
        (by rwa [Fintype.card_coe])
      let g := f.trans (Function.Embedding.subtype _)
      let v := g (.inl none)
      by_cases ho : B≤(nb R v).card
      · exact direct v (hi v (f (.inl none)).property) (by rwa [max_eq_left (by omega)])
      · apply restore s R law g (fun i j a => fa i j a)
        rw [Fintype.card_fin]
        have h := total v
        change _≤(nb (rev R) v).card
        omega

end SumnerLocal.ThreeArmBounds.Pivot.ThreeFork

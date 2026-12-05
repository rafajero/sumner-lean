import Sumner_ForkPlacement

namespace SumnerLocal.ThreeArmBounds.Pivot.ForkSavings
open Finset MixedBrooms SinkExtension
open MixedBrooms.Attachment.Turn.Labels
open MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed
open scoped Classical

private noncomputable def good {V : Type} [Fintype V] (R : V → V → Prop) : Finset V :=
  univ.filter (fun p => 4 ≤ (nb (rev R) p).card)

private theorem good_degree {V : Type} [Fintype V] (R : V → V → Prop) {p : V}
    (mem : p ∈ good R) : 4 ≤ (nb (rev R) p).card := (mem_filter.mp mem).2

private theorem bad_degree {V : Type} [Fintype V] (R : V → V → Prop) {p : V}
    (mem : p ∈ (good R)ᶜ) : (nb (rev R) p).card < 4 :=
  Nat.lt_of_not_ge (fun h => (mem_compl.mp mem) (mem_filter.mpr ⟨mem_univ _,h⟩))

private theorem ambient {V : Type} [Fintype V] (R : V → V → Prop) (S : Finset V) (p : V) :
    StarPacking.deg R S p ≤ (nb R p).card := by
  exact card_le_card (fun v hv => (mem_nb R p v).mpr (mem_filter.mp hv).2)

private theorem all_successors {V : Type} [Fintype V] (R : V → V → Prop) (S : Finset V) (p : V)
    (h : (nb R p).card ≤ StarPacking.deg R S p) : nb R p ⊆ S := by
  let D := S.filter (R p)
  have sub : D ⊆ nb R p := fun v hv => (mem_nb R p v).mpr (mem_filter.mp hv).2
  have eq : D = nb R p := eq_of_subset_of_card_le sub h
  rw [← eq]
  exact filter_subset _ _

private theorem choose_out {V : Type} [Fintype V] (R : V → V → Prop) (ht : Tournament R)
    (S : Finset V) (d : ℕ) (room : 2*d ≤ S.card) (pos : 0 < d) :
    ∃ p ∈ S, d ≤ StarPacking.deg R S p := by
  obtain ⟨p,hp,_,dp⟩ := Attachment.degrees_on R ht S 0 d (by omega)
  exact ⟨p,hp,dp⟩

private theorem at_good {W V : Type} [Fintype W] [Fintype V] {F : W → W → Prop}
    {x : W} {B t : ℕ} (forest : Universal F B) (R : V → V → Prop) (ht : Tournament R)
    (s : Bool) (p : V) (member : p ∈ good R) (branch : B ≤ (nb R p).card)
    (out : Fintype.card W+t ≤ (nb R p).card) : Embeds (Tree F x t s) R := by
  obtain ⟨g,loc⟩ := in_predecessors R ht s p (nb (rev R) p) (fun _ h => h) (good_degree R member)
  apply full_branch forest R ht g (nb R p) (fun v h => (mem_nb R p v).mp h) _ branch out
  intro i h
  exact ((ht _ _).mp ((mem_nb (rev R) _ _).mp (loc i))).2 ((mem_nb R _ _).mp h)

private theorem at_low {W V : Type} [Fintype W] [Fintype V] {F : W → W → Prop}
    {x : W} {B t : ℕ} (forest : Universal F B) (R : V → V → Prop) (ht : Tournament R)
    (s : Bool) (many : 5 ≤ (good R)ᶜ.card) (host : 7 ≤ Fintype.card V) (branch : B+6 ≤ Fintype.card V)
    (leaves : Fintype.card W+t+6 ≤ Fintype.card V) : Embeds (Tree F x t s) R := by
  classical
  obtain ⟨p,hp,⟨g⟩⟩ := choose_low R ht s (good R)ᶜ many (by
    intro c hc; have := bad_degree R hc; have := RootDegrees.degree_total R ht c; omega)
  let used := (univ.erase (0 : Fin 3)).map g.labels
  let O := nb R p \ used
  have usedCard : used.card = 2 := by simp [used]
  have free i : g.labels i ∉ O := by
    intro loc
    by_cases hi : i=0
    · subst i
      exact ((ht _ _).mp g.bridge).2 ((mem_nb R _ _).mp (mem_sdiff.mp loc).1)
    · exact (mem_sdiff.mp loc).2 (mem_map.mpr ⟨i,mem_erase.mpr ⟨hi,mem_univ _⟩,rfl⟩)
  have room : max B (Fintype.card W+t) ≤ O.card := by
    have d := RootDegrees.degree_total R ht p
    have cost := le_card_sdiff used (nb R p)
    have low := bad_degree R hp
    have full : max B (Fintype.card W+t)+6 ≤ Fintype.card V := by
      simpa only [max_add_add_right] using (max_le branch leaves)
    change (nb R p).card - used.card ≤ O.card at cost
    omega
  exact full_branch forest R ht g O (fun v hv => (mem_nb R _ _).mp (mem_sdiff.mp hv).1)
    free ((le_max_left _ _).trans room) ((le_max_right _ _).trans room)

/-- Both signs at order `2n-4`. The large branch needs no marked-source assumption. -/
theorem two_saved {W : Type} [Fintype W] (F : W → W → Prop) (x : W) (s : Bool)
    {B t : ℕ} (forest : Universal F B) (long : B ≤ Fintype.card W+t) (pos : 4 ≤ Fintype.card W+t) :
    Universal (Tree F x t s) (2*(Fintype.card W+t)+4) := by
  intro V _ R ht size
  let b := Fintype.card W+t
  by_cases many : 5 ≤ (good R)ᶜ.card
  · exact at_low forest R ht s many (by omega) (by omega) (by omega)
  · have enough : 2*b ≤ (good R).card := by
      have hc := card_compl (good R)
      have cap := (good R).card_le_univ
      omega
    obtain ⟨p,hp,dp⟩ := choose_out R ht (good R) b enough (by omega)
    have out : b ≤ (nb R p).card := dp.trans (ambient R _ p)
    exact at_good forest R ht s p hp (long.trans out) out

/-- If there are three or four low-indegree vertices and no direct pivot,
borrow a predecessor which misses at most one of the chosen pivot's successors. -/
private theorem source_pool {V : Type} [Fintype V] (R : V → V → Prop) (ht : Tournament R) (b : ℕ)
    (pos : 4 ≤ b) (size : 2*b+2 ≤ Fintype.card V)
    (lower : 3 ≤ (good R)ᶜ.card) (upper : (good R)ᶜ.card ≤ 4)
    (miss : ∀ p ∈ good R, (nb R p).card < b) :
    ∃ p y : V, R y p ∧ (nb R p).card = b-1 ∧ ∃ Q : Finset V,
      b-2 ≤ Q.card ∧ (∀ v ∈ Q, R p v) ∧ (∀ v ∈ Q, R y v) := by
  classical
  let G := good R
  let L := Gᶜ
  have total : L.card+G.card=Fintype.card V := by
    rw [show L=Gᶜ from rfl,card_compl]
    have := G.card_le_univ
    omega
  have bounds (v) (hv : v ∈ G) := miss v hv
  obtain ⟨p,hp,localOut⟩ := choose_out R ht G (b-1) (by
    change L.card ≤ 4 at upper
    omega) (by omega)
  have outP : (nb R p).card = b-1 := by
    have := localOut.trans (ambient R G p)
    have := bounds p hp
    omega
  have allP := all_successors R G p (by rw [outP]; exact localOut)
  have toG {y v : V} (hy : y ∈ L) (hv : v ∈ G) (notOut : ¬R v y) : R y v :=
    (ht _ _).mpr ⟨fun h => (mem_compl.mp hy) (h.symm ▸ hv),notOut⟩
  have toP {y} (hy : y ∈ L) : R y p :=
    toG hy hp (fun h => (mem_compl.mp hy) (allP ((mem_nb R _ _).mpr h)))
  by_cases three : L.card=3
  · have small : G.card ≤ 2*b-1 := by
      by_contra! large
      obtain ⟨v,hv,d⟩ := choose_out R ht G b (by omega) (by omega)
      exact (Nat.not_le_of_lt (bounds v hv)) (d.trans (ambient R _ _))
    have gc : G.card=2*(b-1)+1 := by omega
    have regular := StarPacking.regular_of_cap R ht G (b-1) gc (fun v hv => by
      have := ambient R G v
      have := bounds v hv
      omega)
    have all (v) (hv : v ∈ G) : nb R v ⊆ G := by
      apply all_successors
      rw [regular v hv]
      have := bounds v hv
      omega
    obtain ⟨y,hy⟩ := card_pos.mp (show 0<L.card by omega)
    exact ⟨p,y,toP hy,outP,nb R p,by omega,fun v hv => (mem_nb R p v).mp hv,
      fun v hv => toG hy (allP hv) (fun h => (mem_compl.mp hy) (all v (allP hv) ((mem_nb R _ _).mpr h)))⟩
  · have four : L.card=4 := by change 3≤L.card at lower; change L.card≤4 at upper; omega
    obtain ⟨y,hy,di⟩ := choose_out (rev R) (tournament_reverse ht) L 2 (by omega) (by omega)
    let J := L.filter (fun v => R v y)
    let bad := nb (rev R) y \ J
    have sub : J ⊆ nb (rev R) y := fun v hv => (mem_nb (rev R) y v).mpr (mem_filter.mp hv).2
    have few : bad.card ≤ 1 := by
      change (nb (rev R) y \ J).card ≤ 1
      rw [card_sdiff sub]
      have low := bad_degree R hy
      change 2≤J.card at di
      omega
    let Q := nb R p \ bad
    have room : b-2 ≤ Q.card := by
      have loss := le_card_sdiff bad (nb R p)
      change (nb R p).card-bad.card ≤ Q.card at loss
      omega
    refine ⟨p,y,toP hy,outP,Q,room,fun _ hv => (mem_nb R _ _).mp (mem_sdiff.mp hv).1,?_⟩
    intro v hv
    have h := mem_sdiff.mp hv
    have vg := allP h.1
    exact toG hy vg (fun a => h.2 (mem_sdiff.mpr ⟨(mem_nb (rev R) _ _).mpr a,
      fun j => (mem_compl.mp (mem_filter.mp j).1) vg⟩))

/-- Both signs at order `2n-6`. The extra saving uses an unmarked source
only in the two intermediate low-degree cases. -/
theorem four_saved {W : Type} [Fintype W] [DecidableEq W] (F : W → W → Prop) (x w : W)
    (nx : x ≠ w) (source : ∀ u, ¬ F u w) (s : Bool) {B C t : ℕ}
    (forest : Universal F B) (cut : Universal (RootSlack.Without F w) C)
    (long : B ≤ Fintype.card W+t) (short : C+2 ≤ Fintype.card W+t) (pos : 4 ≤ Fintype.card W+t) :
    Universal (Tree F x t s) (2*(Fintype.card W+t)+2) := by
  intro V _ R ht size
  classical
  let b := Fintype.card W+t
  let G := good R
  let L := Gᶜ
  by_cases large : 5 ≤ L.card
  · exact at_low forest R ht s large (by omega) (by omega) (by omega)
  by_cases direct : ∃ p ∈ G, b ≤ (nb R p).card
  · obtain ⟨p,hp,out⟩ := direct
    exact at_good forest R ht s p hp (long.trans out) out
  have lower : 3 ≤ L.card := by
    by_contra! small
    have enough : 2*b ≤ G.card := by
      have hc : L.card = Fintype.card V-G.card := card_compl G
      have := G.card_le_univ
      omega
    obtain ⟨p,hp,out⟩ := choose_out R ht G b enough (by omega)
    exact direct ⟨p,hp,out.trans (ambient R _ p)⟩
  obtain ⟨p,y,yp,pc,Q,room,fromP,fromY⟩ := source_pool R ht b pos size lower
    (by change L.card ≤ 4; omega)
    (fun p hp => Nat.lt_of_not_ge (fun out => direct ⟨p,hp,out⟩))
  have into := RootDegrees.degree_total R ht p
  have inroom : 4 ≤ ((nb (rev R) p).erase y).card := by
    rw [card_erase_of_mem ((mem_nb (rev R) p y).mpr yp)]
    change 4 ≤ (nb (rev R) p).card - 1
    change 2*b+2 ≤ Fintype.card V at size
    omega
  exact with_source nx source cut R ht yp s inroom (by rw [pc]) Q fromP fromY (by
    change C+2 ≤ b at short
    omega)

end SumnerLocal.ThreeArmBounds.Pivot.ForkSavings

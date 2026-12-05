import Sumner_RegularFork

namespace SumnerLocal.ThreeArmBounds.Pivot.BilateralFork
open Finset MixedBrooms SinkExtension Attachment.Graft BranchJoin ForkSavings
open MixedBrooms.Attachment.Turn.Labels
open MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed
open scoped Classical

private theorem ambient {V : Type} [Fintype V] (R : V → V → Prop) (S : Finset V) (p : V) :
    StarPacking.deg R S p ≤ (nb R p).card :=
  card_le_card (fun v hv => (mem_nb R p v).mpr (mem_filter.mp hv).2)

private theorem all_inside {V : Type} [Fintype V] (R : V → V → Prop) (S : Finset V) (p : V)
    (h : (nb R p).card ≤ StarPacking.deg R S p) : nb R p ⊆ S := by
  let D := S.filter (R p)
  have sub : D ⊆ nb R p := fun v hv => (mem_nb R p v).mpr (mem_filter.mp hv).2
  rw [← eq_of_subset_of_card_le sub h]; exact filter_subset _ _

private theorem choose_degree {V : Type} [Fintype V] (R : V → V → Prop) (ht : Tournament R)
    (S : Finset V) (d : ℕ) (room : 2*d ≤ S.card) (pos : 0<d) :
    ∃ v ∈ S, d ≤ StarPacking.deg R S v := by
  obtain ⟨v,hv,_,dv⟩ := Attachment.degrees_on R ht S 0 d (by omega)
  exact ⟨v,hv,dv⟩

/-- An incoming forest with a distinguished set of roots must also fit beside
a pivot of the regular (2a−1)-vertex block at the extreme of the score split. -/
def RegularCase {A : Type} (D : A → A → Prop) (mark : A → Prop) (a : ℕ) : Prop :=
  ∀ {V : Type} [Fintype V] (R : V → V → Prop), Tournament R → ∀ L : Finset V,
    L.card=2*(a-1)+1 → (∀ v ∈ L, StarPacking.deg (rev R) L v=a-1) →
    ∃ p ∈ L, ∃ g : A ↪ V, (∀ i, g i ∈ L) ∧ (∀ i, g i ≠ p) ∧
      (∀ i j, D i j → R (g i) (g j)) ∧ ∀ i, mark i → R (g i) p

/-- A reusable two-sided criterion. The numerical order is 2n−6 when a
is the number of vertices in the left forest, b = |F|+t and n = 1+a+b. -/
theorem four_saved {A W : Type} [Fintype W] [DecidableEq W]
    (D : A → A → Prop) (mark : A → Prop) {a : ℕ} (ha : 3 ≤ a)
    (left : Universal D a) (small : RegularCase D mark a)
    (F : W → W → Prop) (x w : W) (nx : x ≠ w) (src : ∀ u, ¬F u w)
    {B C t : ℕ} (whole : Universal F B) (cut : Universal (RootSlack.Without F w) C)
    (fullRoom : B ≤ Fintype.card W+t) (cutRoom : C+2 ≤ Fintype.card W+t)
    (hb : 4 ≤ Fintype.card W+t) :
    Universal (BranchJoin.Arc D (Padded F t) mark (roots x)) (2*(a+(Fintype.card W+t))-4) := by
  intro V _ R ht size
  classical
  let b := Fintype.card W+t
  let G := univ.filter (fun p => a ≤ (nb (rev R) p).card)
  let L := Gᶜ
  have total : L.card+G.card=Fintype.card V := by
    rw [show L=Gᶜ from rfl,card_compl]; have := G.card_le_univ; omega
  have low (p) (hp : p ∈ L) : (nb (rev R) p).card<a := by
    exact Nat.lt_of_not_ge (fun h => (mem_compl.mp hp) (mem_filter.mpr ⟨mem_univ _,h⟩))
  have right : Universal (Padded F t) b :=
    fun R ht room => pad_bound (by exact @whole) t fullRoom R ht room
  by_cases direct : ∃ p ∈ G, b≤(nb R p).card
  · obtain ⟨p,hp,op⟩ := direct
    exact simple (by exact @left) (by exact @right) R ht p (mem_filter.mp hp).2 op
  have miss (p) (hp : p ∈ G) : (nb R p).card<b :=
    Nat.lt_of_not_ge (fun h => direct ⟨p,hp,h⟩)
  have upper : G.card≤2*b-1 := by
    by_contra! many
    obtain ⟨p,hp,dp⟩ := choose_degree R ht G b (by omega) (by dsimp [b]; omega)
    exact (Nat.not_le_of_lt (miss p hp)) (dp.trans (ambient R _ _))
  have cap : L.card≤2*a-1 := PendantPivot.few_predecessors R ht a
  have sz : 2*(a+b)-4 ≤ Fintype.card V := size
  by_cases saturated : L.card=2*a-1
  · have reg := StarPacking.regular_of_cap (rev R) (tournament_reverse ht) L (a-1)
      (by omega) (fun v hv => by have := ambient (rev R) L v; have := low v hv; omega)
    have across (u) (hu : u∈L) (v) (hv : v∈G) : R u v := by
      refine (ht _ _).mpr ⟨fun eq => (mem_compl.mp hu) (eq.symm ▸ hv),?_⟩
      intro vu
      have within := all_inside (rev R) L u (by rw [reg u hu]; have := low u hu; omega)
      exact (mem_compl.mp (within ((mem_nb (rev R) u v).mpr vu))) hv
    obtain ⟨p,hp,g,gl,gp,ga,ig⟩ := small R ht L (by omega) reg
    obtain ⟨f,fa,fl⟩ := in_pool (by exact @right) R ht G (by change 4≤b at hb; omega)
    exact join p g f (fun i j eq => (mem_compl.mp (gl i)) (eq.symm ▸ fl j)) gp
      (fun j => ((ht _ _).mp (across _ hp _ (fl j))).1.symm) ga fa ig
      (fun j _ => across _ hp _ (fl j))
  · have lower : 2*a-3 ≤ L.card := by omega
    obtain ⟨p,hp,dp⟩ := choose_degree R ht G (b-1) (by omega) (by change 4≤b at hb; omega)
    have pc : (nb R p).card=b-1 := by have := dp.trans (ambient R G p); have := miss p hp; omega
    have allP := all_inside R G p (by rw [pc]; exact dp)
    obtain ⟨y,hy,dy⟩ := choose_degree (rev R) (tournament_reverse ht) L (a-2) (by omega) (by omega)
    have toG (v) (hv : v∈G) (notArc : ¬R v y) : R y v :=
      (ht _ _).mpr ⟨fun eq => (mem_compl.mp hy) (eq.symm ▸ hv),notArc⟩
    have yp := toG p hp (fun py => (mem_compl.mp hy) (allP ((mem_nb R _ _).mpr py)))
    let I := L.filter (fun v => R v y)
    let bad := nb (rev R) y \ I
    have sub : I ⊆ nb (rev R) y := fun v hv => (mem_nb (rev R) y v).mpr (mem_filter.mp hv).2
    have few : bad.card≤1 := by
      dsimp [bad]; rw [card_sdiff sub]; have := low y hy; change a-2 ≤ I.card at dy; omega
    let Q := nb R p \ bad
    have common (v) (hv : v ∈ Q) : R y v := by
      have h := mem_sdiff.mp hv
      exact toG v (allP h.1) (fun vy => h.2 (mem_sdiff.mpr ⟨(mem_nb (rev R) _ _).mpr vy,
        fun hI => (mem_compl.mp (mem_filter.mp hI).1) (allP h.1)⟩))
    have hi : a ≤ ((nb (rev R) p).erase y).card := by
      rw [card_erase_of_mem ((mem_nb (rev R) p y).mpr yp)]
      have := RootDegrees.degree_total R ht p
      change 4≤b at hb
      omega
    have hq : C ≤ Q.card := by
      have loss := le_card_sdiff bad (nb R p)
      change (nb R p).card-bad.card ≤ Q.card at loss
      change C+2≤b at cutRoom
      omega
    exact borrowed nx src (by exact @left) (by exact @cut) R ht yp hi (by rw [pc]) Q
      (fun _ hv => (mem_nb R _ _).mp (mem_sdiff.mp hv).1) common hq

theorem positive {W : Type} [Fintype W] [DecidableEq W] (F : W → W → Prop) (x w : W)
    (nx : x≠w) (src : ∀ u, ¬F u w) (s : Bool) {B C r t : ℕ}
    (hr : 0<r) (whole : Universal F B) (cut : Universal (RootSlack.Without F w) C)
    (fullRoom : B ≤ Fintype.card W+t) (cutRoom : C+2 ≤ Fintype.card W+t)
    (hb : 4 ≤ Fintype.card W+t) :
    Universal (Family (Tips s) 0 F x r t) (2*(3+r+(Fintype.card W+t))-4) := by
  have fork : Universal (Tips s) 4 := by
    intro V _ R ht size
    obtain ⟨g,ga⟩ := StarPacking.star_bound 2 s R ht (by simpa using size)
    let m : Fin 3 ↪ Option (Fin 2) := ⟨[none,some 0,some 1].get,by decide⟩
    refine ⟨m.trans g,?_⟩
    intro u v h
    apply ga
    have three' : ∀ j : Fin 3, j=0 ∨ j=1 ∨ j=2 := by decide
    rcases three' u with rfl|rfl|rfl <;> rcases three' v with rfl|rfl|rfl <;>
      cases s <;> first | rfl | exact False.elim (by revert h; decide)
  have lc : Universal (Padded (Tips s) r) (3+r) := by
    intro V _ R ht size
    exact pad_bound (by exact @fork) r (by rw [Fintype.card_fin]; omega)
      R ht (by rwa [Fintype.card_fin])
  have sc : RegularCase (Padded (Tips s) r) (roots 0) (3+r) := by
    intro V _ R ht L size reg
    apply regular_fork R ht L r hr s (by omega)
    intro p hp; have := reg p hp; omega
  intro V _ R ht size
  exact four_saved _ _ (by omega : 3≤3+r) (by exact @lc) (by exact @sc) F x w nx src
    (by exact @whole) (by exact @cut) fullRoom cutRoom hb R ht size

end SumnerLocal.ThreeArmBounds.Pivot.BilateralFork

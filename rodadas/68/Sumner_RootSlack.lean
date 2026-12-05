import Sumner_PendantLabels
import Sumner_StarPairs

namespace SumnerLocal.ThreeArmBounds.Pivot.RootSlack
open Finset MixedBrooms SinkExtension
open MixedBrooms.Attachment.Turn.Labels
open MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed
open scoped Classical

private theorem within_degree {V : Type} [Fintype V] (R : V → V → Prop)
    (S : Finset V) (v : V) : StarPacking.deg R S v ≤ (nb R v).card := by
  classical
  exact card_le_card (fun x hx => (mem_nb R v x).mpr (mem_filter.mp hx).2)

/-- At the first order below the degree-selection bound, failure forces a
complete directed cut between the two sets of low-degree vertices. -/
theorem degree_split {V : Type} [Fintype V] (R : V → V → Prop) (ht : Tournament R)
    {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (size : 2*(a+b)-2 ≤ Fintype.card V) :
    (∃ p, a ≤ (nb (rev R) p).card ∧ b ≤ (nb R p).card) ∨
    ∃ L U : Finset V, Disjoint L U ∧ L ∪ U = univ ∧ L.card = 2*a-1 ∧ U.card = 2*b-1 ∧
      (∀ u ∈ L, ∀ v ∈ U, R u v) ∧ (∀ v ∈ U, (nb R v).card = b-1) := by
  classical
  by_cases ok : ∃ p, a ≤ (nb (rev R) p).card ∧ b ≤ (nb R p).card
  · exact Or.inl ok
  right
  let L := univ.filter (fun v => (nb (rev R) v).card < a)
  let U := univ.filter (fun v => (nb R v).card < b)
  have lowL (v) (hv : v ∈ L) : (nb (rev R) v).card < a := (mem_filter.mp hv).2
  have lowU (v) (hv : v ∈ U) : (nb R v).card < b := (mem_filter.mp hv).2
  have part : L ∪ U = univ := by
    ext v
    simp only [L,U,mem_union,mem_filter,mem_univ,true_and,iff_true]
    by_contra! miss
    exact ok ⟨v,miss.1,miss.2⟩
  have apart : Disjoint L U := disjoint_left.mpr (fun v vl vu => by
    have := RootDegrees.degree_total R ht v
    have := lowL v vl
    have := lowU v vu
    omega)
  have smallL : L.card ≤ 2*a-1 := by
    have eq : L = (univ.filter (fun v => a ≤ (nb (rev R) v).card))ᶜ := by
      ext v
      simp [L]
    rw [eq]
    exact PendantPivot.few_predecessors R ht a
  have smallU : U.card ≤ 2*b-1 := by
    have eq : U = (univ.filter (fun v => b ≤ (nb (rev (rev R)) v).card))ᶜ := by
      ext v
      simp [U,rev]
    rw [eq]
    exact PendantPivot.few_predecessors (rev R) (tournament_reverse ht) b
  have both := congrArg Finset.card part
  rw [card_union_of_disjoint apart,card_univ] at both
  have lc : L.card = 2*a-1 := by omega
  have uc : U.card = 2*b-1 := by omega
  have lr := StarPacking.regular_of_cap (rev R) (tournament_reverse ht) L (a-1)
    (by omega) (fun v hv => by have := within_degree (rev R) L v; have := lowL v hv; omega)
  have ur := StarPacking.regular_of_cap R ht U (b-1)
    (by omega) (fun v hv => by have := within_degree R U v; have := lowU v hv; omega)
  refine ⟨L,U,apart,part,lc,uc,?_,?_⟩
  · intro u hu v hv
    refine (ht u v).mpr ⟨fun e => disjoint_left.mp apart hu (e.symm ▸ hv),?_⟩
    intro vu
    have split := StarPacking.deg_union (rev R) apart u
    rw [part] at split
    change (nb (rev R) u).card = _ at split
    have pos : 0 < StarPacking.deg (rev R) U u := card_pos.mpr ⟨v,mem_filter.mpr ⟨hv,vu⟩⟩
    have := lowL u hu
    have := lr u hu
    omega
  · intro v hv
    have := ur v hv
    have := within_degree R U v
    have := lowU v hv
    omega

/-- The image of `p` is chosen before any forbidden set for the image of `x`. -/
def RootOptions {X V : Type} (D : X → X → Prop) (p x : X) (R : V → V → Prop) (k : ℕ) : Prop :=
  ∃ v : V, ∀ S : Finset V, S.card < k →
    ∃ f : X ↪ V, (∀ i j, D i j → R (f i) (f j)) ∧ f p = v ∧ f x ∉ S

/-- Equivalently for the lower bound, at least `k` individual host vertices
are feasible images of the root with that common pivot. -/
theorem RootOptions.card_images {X V : Type} [Fintype V] {D : X → X → Prop}
    {p x : X} {R : V → V → Prop} {k : ℕ} (h : RootOptions D p x R k) :
    ∃ v : V, ∃ T : Finset V, k ≤ T.card ∧ ∀ y ∈ T,
      ∃ f : X ↪ V, (∀ i j, D i j → R (f i) (f j)) ∧ f p = v ∧ f x = y := by
  classical
  obtain ⟨v,avoid⟩ := h
  let T := univ.filter (fun y =>
    ∃ f : X ↪ V, (∀ i j, D i j → R (f i) (f j)) ∧ f p = v ∧ f x = y)
  refine ⟨v,T,?_,fun y hy => (mem_filter.mp hy).2⟩
  by_contra! small
  obtain ⟨f,edges,hp,hx⟩ := avoid T small
  exact hx (mem_filter.mpr ⟨mem_univ _,f,edges,hp,rfl⟩)

/-- Delete a vertex from a relation while retaining the other labels. -/
abbrev Without {W : Type} (F : W → W → Prop) (w : W) :=
  fun u v : {x : W // x ≠ w} => F u.val v.val

private theorem in_pool {W V : Type} [Fintype V] {F : W → W → Prop} {B : ℕ}
    (bound : Universal F B) (R : V → V → Prop) (ht : Tournament R) (S : Finset V)
    (room : B ≤ S.card) :
    ∃ g : W ↪ V, (∀ u v, F u v → R (g u) (g v)) ∧ ∀ u, g u ∈ S := by
  classical
  obtain ⟨f,arcs⟩ := bound _ (tournament_pull ht
    (Subtype.val_injective : Function.Injective (Subtype.val : (↑S : Type) → V)))
    (by rwa [Fintype.card_coe])
  exact ⟨f.trans (Function.Embedding.subtype _),arcs,fun u => (f u).property⟩

private theorem complete {W V : Type} [DecidableEq W] [Fintype W] [Fintype V]
    (F : W → W → Prop) (x : W) (R : V → V → Prop) (ht : Tournament R) (p : V)
    (g : W ↪ V) (arcs : ∀ u v, F u v → R (g u) (g v))
    (apart : ∀ w, p ≠ g w) (bridge : R p (g x)) {a t : ℕ}
    (incoming : a ≤ (nb (rev R) p \ univ.map g).card)
    (outgoing : t ≤ (nb R p \ univ.map g).card) :
    ∃ f : ((Option W ⊕ Fin t) ⊕ Fin a) ↪ V,
      (∀ u v, PendantPivot.Family F {x} a t u v → R (f u) (f v)) ∧
      f (.inl (.inl none)) = p ∧ f (.inl (.inl (some x))) = g x := by
  classical
  obtain ⟨I,si,ci⟩ := le_card_iff_exists_subset_card.mp incoming
  obtain ⟨O,so,co⟩ := le_card_iff_exists_subset_card.mp outgoing
  let i := labels I ci
  let o := labels O co
  have il (j) := mem_sdiff.mp (si (labels_mem I ci j))
  have ol (j) := mem_sdiff.mp (so (labels_mem O co j))
  have inArc j : R (i j) p := (mem_nb (rev R) _ _).mp (il j).1
  have outArc j : R p (o j) := (mem_nb R _ _).mp (ol j).1
  have used w : g w ∈ univ.map g := mem_map.mpr ⟨w,mem_univ _,rfl⟩
  let u : Option W ↪ V := ⟨fun w => w.elim p g, by
    rintro (_|a) (_|b) eq
    · rfl
    · exact (apart _ eq).elim
    · exact (apart _ eq.symm).elim
    · exact congrArg some (g.injective eq)⟩
  let f := combine u o (by
    rintro (_|w) j e
    · exact ((ht _ _).mp (outArc j)).1 e
    · exact (ol j).2 (e ▸ used w))
  let k := combine f i (by
    rintro ((_ | w) | l) j e
    · exact ((ht _ _).mp (inArc j)).1 e.symm
    · exact (il j).2 (e ▸ used w)
    · exact ((ht _ _).mp (outArc l)).2 (e.symm ▸ inArc j))
  refine ⟨k,?_,rfl,rfl⟩
  rintro (((_|u)|j)|i) (((_|v)|l)|h) edge
  all_goals simp [PendantPivot.Family,PendantPivot.Forward,LeafTransfer.Add,PendantPivot.Trunk] at edge
  · subst v
    exact bridge
  · exact outArc l
  · exact arcs u v edge
  · exact inArc i

private noncomputable def replace {W V : Type} [DecidableEq W] (w : W) (y : V)
    (g : {u : W // u ≠ w} ↪ V) (apart : ∀ u, g u ≠ y) : W ↪ V :=
  ⟨fun u => if hu : u ≠ w then g ⟨u,hu⟩ else y, by
    intro u v h
    by_cases hu : u ≠ w <;> by_cases hv : v ≠ w
    · simp only [dif_pos hu,dif_pos hv] at h
      exact congrArg Subtype.val (g.injective h)
    · simp only [dif_pos hu,dif_neg hv] at h
      exact (apart _ h).elim
    · simp only [dif_neg hu,dif_pos hv] at h
      exact (apart _ h.symm).elim
    · exact (not_ne_iff.mp hu).trans (not_ne_iff.mp hv).symm⟩

/-- With one non-root source, the one-branch family fits at order `2n-4`
once both branch bounds fit the outgoing budget. The one common pivot works
for at least `q+1` possible root images, with `q` positions forbidden at will. -/
theorem family {W V : Type} [DecidableEq W] [Fintype W] [Fintype V]
    (F : W → W → Prop) (x w : W) (nx : x ≠ w) (source : ∀ u, ¬ F u w)
    {B C a t q : ℕ} (full : Universal F B) (cut : Universal (Without F w) C)
    (ha : 0 < a) (hb : 2 ≤ Fintype.card W+t)
    (wholeRoom : B+q ≤ Fintype.card W+t) (cutRoom : C+q+1 ≤ Fintype.card W+t)
    (R : V → V → Prop) (ht : Tournament R)
    (size : 2*(Fintype.card W+a+t)-2 ≤ Fintype.card V) :
    RootOptions (PendantPivot.Family F {x} a t) (.inl (.inl none)) (.inl (.inl (some x))) R (q+1) := by
  classical
  let b := Fintype.card W+t
  have available (S T : Finset V) (cs : T.card < q+1) (h : B+q ≤ S.card) :
      B ≤ (S \ T).card := by have := le_card_sdiff T S; omega
  rcases degree_split R ht ha (show 0<b by dsimp [b]; omega) (by dsimp [b]; omega :
      2*(a+b)-2 ≤ Fintype.card V) with good|split
  · obtain ⟨p,ip,op⟩ := good
    refine ⟨p,fun S hs => ?_⟩
    obtain ⟨g,arcs,mem⟩ := in_pool (by exact @full) R ht (nb R p \ S)
      (available _ _ hs (wholeRoom.trans op))
    have inside u := mem_sdiff.mp (mem u)
    have edge u : R p (g u) := (mem_nb R _ _).mp (inside u).1
    have separate u : p ≠ g u := ((ht _ _).mp (edge u)).1
    have usedSize : (univ.map g).card = Fintype.card W := by simp
    have inFree : nb (rev R) p \ univ.map g = nb (rev R) p := by
      apply sdiff_eq_left.mpr
      refine disjoint_left.mpr (fun _ hi hu => ?_)
      obtain ⟨u,_,rfl⟩ := mem_map.mp hu
      exact ((ht _ _).mp (edge u)).2 ((mem_nb (rev R) _ _).mp hi)
    have outFree := le_card_sdiff (univ.map g) (nb R p)
    obtain ⟨f,fe,fp,fx⟩ := complete F x R ht p g arcs separate (edge x) (a:=a) (t:=t)
      (by rwa [inFree]) (by dsimp [b] at op; omega : t ≤ (nb R p \ univ.map g).card)
    exact ⟨f,fe,fp,by rw [fx]; exact (inside x).2⟩
  · obtain ⟨L,U,_,part,lc,uc,across,outcount⟩ := split
    obtain ⟨p,hp⟩ := card_pos.mp (show 0<U.card by dsimp [b] at uc; omega)
    obtain ⟨y,hy⟩ := card_pos.mp (show 0<L.card by omega)
    have yp := across y hy p hp
    have oy : y ∉ nb R p := fun h => ((ht _ _).mp yp).2 ((mem_nb R _ _).mp h)
    have out := outcount p hp
    have into := RootDegrees.degree_total R ht p
    refine ⟨p,fun S hs => ?_⟩
    have room : C ≤ (nb R p \ S).card := by
      have := le_card_sdiff S (nb R p)
      dsimp [b] at out
      omega
    obtain ⟨f,arcs,mem⟩ := in_pool (by exact @cut) R ht (nb R p \ S) room
    have inside u := mem_sdiff.mp (mem u)
    have edge u : R p (f u) := (mem_nb R _ _).mp (inside u).1
    have inU u : f u ∈ U := by
      have both : f u ∈ L ∪ U := by rw [part]; exact mem_univ _
      exact (mem_union.mp both).resolve_left (fun hl => ((ht _ _).mp (edge u)).2 (across _ hl p hp))
    have apartY u : f u ≠ y := fun h => oy (h ▸ (inside u).1)
    let g := replace w y f apartY
    have other (u : W) (hu : u ≠ w) : g u = f ⟨u,hu⟩ := dif_pos hu
    have self : g w = y := dif_neg (fun hn => hn rfl)
    have sep u : p ≠ g u := by
      by_cases hu : u ≠ w
      · rw [other u hu]; exact ((ht _ _).mp (edge ⟨u,hu⟩)).1
      · rw [not_ne_iff.mp hu,self]; exact ((ht _ _).mp yp).1.symm
    have allArcs u v (h : F u v) : R (g u) (g v) := by
      have hv : v ≠ w := fun e => source u (e ▸ h)
      rw [other v hv]
      by_cases hu : u ≠ w
      · rw [other u hu]; exact arcs ⟨u,hu⟩ ⟨v,hv⟩ h
      · rw [not_ne_iff.mp hu,self]
        exact across y hy _ (inU ⟨v,hv⟩)
    have used : univ.map g = insert y (univ.map f) := by
      ext z
      simp only [mem_insert,mem_map,mem_univ,true_and]
      constructor
      · rintro ⟨u,rfl⟩
        by_cases hu : u ≠ w
        · exact Or.inr ⟨⟨u,hu⟩,(other u hu).symm⟩
        · exact Or.inl (by rw [not_ne_iff.mp hu,self])
      · rintro (rfl|⟨u,rfl⟩)
        · exact ⟨w,self⟩
        · exact ⟨u.val,other u.val u.property⟩
    have inFree : a ≤ (nb (rev R) p \ univ.map g).card := by
      rw [used,sdiff_insert]
      have eq : nb (rev R) p \ univ.map f = nb (rev R) p := by
        apply sdiff_eq_left.mpr
        refine disjoint_left.mpr (fun _ h hz => ?_)
        obtain ⟨u,_,rfl⟩ := mem_map.mp hz
        exact ((ht _ _).mp (edge u)).2 ((mem_nb (rev R) _ _).mp h)
      rw [eq,card_erase_of_mem ((mem_nb (rev R) _ _).mpr yp)]
      dsimp [b] at out
      omega
    have outFree : t ≤ (nb R p \ univ.map g).card := by
      rw [used,sdiff_insert_of_not_mem oy]
      have c : (univ.map f).card = Fintype.card W-1 := by
        rw [card_map,card_univ,Fintype.card_subtype_compl]
        simp
      have count := le_card_sdiff (univ.map f) (nb R p)
      rw [c] at count
      dsimp [b] at out
      have positive : 0 < Fintype.card W := Fintype.card_pos_iff.mpr ⟨x⟩
      exact Nat.le_trans (by omega : t ≤ (nb R p).card - (Fintype.card W-1)) count
    obtain ⟨h,he,hp',hx⟩ := complete F x R ht p g allArcs sep
      (by rw [other x nx]; exact edge ⟨x,nx⟩) inFree outFree
    exact ⟨h,he,hp',by rw [hx,other x nx]; exact (inside ⟨x,nx⟩).2⟩

end SumnerLocal.ThreeArmBounds.Pivot.RootSlack

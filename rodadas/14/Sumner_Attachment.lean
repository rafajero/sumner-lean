import Sumner_MixedCentre

/-! Additional private leaves at the marked vertex g. -/
namespace SumnerLocal.MixedBrooms.Attachment
open Finset
variable {V : Type} [Fintype V]

/-- Choose the new leaves first; the entire old branch must avoid them. -/
def At (R : V → V → Prop) (i k r s : ℕ) (g : V) : Prop :=
  ∃ I O : Finset V, I.card = r ∧ O.card = s ∧ Disjoint I O ∧
    (∀ x ∈ I, R x g) ∧ (∀ x ∈ O, R g x) ∧
    MixedCentre.At R i k (fun v => v ∉ I ∧ v ∉ O) g

noncomputable def marks (r s : ℕ) := 2*r+2+(2*s-1)
noncomputable def starSize (i k : ℕ) := (2*i-1)+(2*k-1)+1

private noncomputable def nb (R : V → V → Prop) (S : Finset V) (x : V) : Finset V := by
  classical exact S.filter (R x)
private theorem mem_nb {R : V → V → Prop} {S : Finset V} {x y : V} :
    y ∈ nb R S x ↔ y ∈ S ∧ R x y := by classical simp [nb]

/-- The round-9 degree lemma inside a specified set of allowed vertices. -/
theorem degrees_on (R : V → V → Prop) (ht : Tournament R) (S : Finset V) (a b : ℕ)
    (size : (2*a-1)+(2*b-1) < S.card) :
    ∃ c ∈ S, a ≤ (nb (fun x y => R y x) S c).card ∧ b ≤ (nb R S c).card := by
  classical
  let U := {v : V // v ∈ S}
  let rel (x y : U) := R x.val y.val
  have law : Tournament rel := by
    intro x y; change R x.val y.val ↔ x ≠ y ∧ ¬ R y.val x.val
    rw [ht]; exact and_congr_left (fun _ => not_congr Subtype.ext_iff.symm)
  have cs : Fintype.card U = S.card := Fintype.card_coe _
  obtain ⟨v,hi,ho⟩ := score rel law a b (by omega)
  let incl : U ↪ V := ⟨Subtype.val,Subtype.val_injective⟩
  obtain ⟨I,hI,ci⟩ := le_card_iff_exists_subset_card.mp hi
  obtain ⟨O,hO,co⟩ := le_card_iff_exists_subset_card.mp ho
  have lift {T : V → V → Prop} {F : Finset U} (ok : ∀ y ∈ F, T v y) :
      F.map incl ⊆ nb T S v.val := by
    intro z hz
    obtain ⟨y,hy,rfl⟩ := mem_map.mp hz
    exact mem_nb.mpr ⟨y.property,ok y hy⟩
  have lin := card_le_card (lift (T := fun x y => R y x) (fun y hy => (mem_filter.mp (hI hy)).2))
  have lout := card_le_card (lift (T := R) (fun y hy => (mem_filter.mp (hO hy)).2))
  rw [card_map,ci] at lin; rw [card_map,co] at lout
  exact ⟨v,v.property,lin,lout⟩

private theorem without (A B : Finset V) [DecidableEq V] : A.card ≤ (A \ B).card + B.card := by
  calc
    A.card = (A \ B).card + (A ∩ B).card := (card_sdiff_add_card_inter A B).symm
    _ ≤ _ := Nat.add_le_add_left (card_le_card (inter_subset_right A B)) _

-- A and B are the reserved leaf sets at g. The pool for c is dominated
-- by p and excludes all the marked-side roles.
private theorem build (R : V → V → Prop) (ht : Tournament R) {i k r s : ℕ}
    {p g : V} {A B Q : Finset V} (ca : A.card = r) (cb : B.card = s)
    (ins : ∀ x ∈ A, R x g) (outs : ∀ x ∈ B, R g x)
    (pg : R p g) (pa : p ∉ A) (pb : p ∉ B) (room : starSize i k ≤ Q.card)
    (pool : ∀ x ∈ Q, x ∉ A ∧ x ∉ B ∧ x ≠ g ∧ R p x) : At R i k r s g := by
  classical
  obtain ⟨c,hc,hi,ho⟩ := degrees_on R ht Q i k (by unfold starSize at room; omega)
  obtain ⟨L,hL,cl⟩ := le_card_iff_exists_subset_card.mp hi
  obtain ⟨K,hK,ck⟩ := le_card_iff_exists_subset_card.mp ho
  have hh : ¬ R g g := fun e => ((ht g g).mp e).1 rfl
  have dc := pool c hc
  refine ⟨A,B,ca,cb,disjoint_left.mpr (fun _ ha hb =>
    ((ht _ _).mp (ins _ ha)).2 (outs _ hb)),ins,outs,
    p,c,L,K,⟨pa,pb⟩,⟨dc.1,dc.2.1⟩,⟨fun e => hh (ins _ e),fun e => hh (outs _ e)⟩,
    dc.2.2.1,dc.2.2.2,pg,cl,ck,?_,?_⟩
  · intro z hz
    obtain ⟨zq,zc⟩ := mem_nb.mp (hL hz)
    obtain ⟨za,zb,zg,pz⟩ := pool _ zq
    exact ⟨⟨za,zb⟩,((ht p z).mp pz).1.symm,zg,zc⟩
  · intro z hz
    obtain ⟨zq,cz⟩ := mem_nb.mp (hK hz)
    obtain ⟨za,zb,zg,_⟩ := pool _ zq
    exact ⟨⟨za,zb⟩,zg,cz⟩

/-- A linear sufficient host order for the optimal eventual mark count.
Here M and X are disjoint; their union need not be the whole host. -/
theorem sufficient (R : V → V → Prop) (ht : Tournament R) (i k r s : ℕ)
    (M X : Finset V) (apart : Disjoint M X) (hm : marks r s ≤ M.card)
    (hx : r+s+3*starSize i k-1 ≤ X.card) : ∃ g ∈ M, At R i k r s g := by
  classical
  let K := starSize i k
  have positive : 0 < K := by simp [K,starSize]
  change r+s+3*K-1 ≤ X.card at hx
  let A := M.filter (fun v => K+s ≤ (nb R X v).card)
  let B := M \ A
  have am {v} (vA : v ∈ A) : v ∈ M := (mem_filter.mp vA).1
  have bm {v} (vB : v ∈ B) : v ∈ M := (mem_sdiff.mp vB).1
  have nx {v} (vm : v ∈ M) : v ∉ X := fun vx => disjoint_left.mp apart vm vx
  have ax {v} (vA : v ∈ A) : K+s ≤ (nb R X v).card := (mem_filter.mp vA).2
  by_cases many : 2*r+2 ≤ A.card
  · obtain ⟨g,ga,hi,_⟩ := degrees_on R ht A (r+1) 0 (by omega)
    obtain ⟨P,hP,cp⟩ := le_card_iff_exists_subset_card.mp hi
    obtain ⟨p,hp⟩ := card_pos.mp (show 0 < P.card by omega)
    obtain ⟨pa,pg⟩ := mem_nb.mp (hP hp)
    obtain ⟨O,hO,co⟩ := le_card_iff_exists_subset_card.mp (show s ≤ (nb R X g).card by have := ax ga; omega)
    let I := P.erase p
    have inc {z} (hz : z ∈ I) := (mem_nb.mp (hP (mem_erase.mp hz).2))
    have out {z} (hz : z ∈ O) := mem_nb.mp (hO hz)
    let Q := nb R X p \ O
    have room : K ≤ Q.card := by
      have := without (nb R X p) O; have := ax pa; change K ≤ (nb R X p \ O).card; omega
    refine ⟨g,am ga,build R ht (A := I) (B := O) (Q := Q) (by simp [I,card_erase_of_mem hp,cp])
      co (fun _ h => (inc h).2) (fun _ h => (out h).2) pg (not_mem_erase _ _)
      (fun h => nx (am pa) (out h).1) room ?_⟩
    intro z hz
    obtain ⟨zp,zo⟩ := mem_sdiff.mp hz
    obtain ⟨zx,pz⟩ := mem_nb.mp zp
    exact ⟨fun h => nx (am (inc h).1) zx,zo,fun e => nx (am ga) (e ▸ zx),pz⟩
  · have cs : B.card = M.card - A.card := card_sdiff (filter_subset _ _)
    obtain ⟨g,gb,_,og⟩ := degrees_on R ht B 0 s (by unfold marks at hm; omega)
    obtain ⟨O,hO,co⟩ := le_card_iff_exists_subset_card.mp og
    let Y := nb (fun x y => R y x) X g
    have notrich : (nb R X g).card < K+s := by
      by_contra! h
      exact (mem_sdiff.mp gb).2 (mem_filter.mpr ⟨bm gb,h⟩)
    have split : Y = X \ nb R X g := by
      ext v
      simp only [Y,mem_nb,mem_sdiff]
      constructor
      · rintro ⟨vx,vg⟩; exact ⟨vx,fun e => ((ht v g).mp vg).2 e.2⟩
      · rintro ⟨vx,h⟩
        exact ⟨vx,(ht v g).mpr ⟨fun e => nx (bm gb) (e ▸ vx),fun gv => h ⟨vx,gv⟩⟩⟩
    have yr : r+2*K ≤ Y.card := by
      have z := without X (nb R X g); rw [← split] at z; omega
    obtain ⟨I,hI,ci⟩ := le_card_iff_exists_subset_card.mp (show r ≤ Y.card by omega)
    let Z := Y \ I
    have zr : 2*K ≤ Z.card := by change 2*K ≤ (Y \ I).card; rw [card_sdiff hI,ci]; omega
    obtain ⟨p,pz,_,supply⟩ := degrees_on R ht Z 0 K (by omega)
    have toG {v} (vz : v ∈ Z) := mem_nb.mp (mem_sdiff.mp vz).1
    have out {v} (vo : v ∈ O) := mem_nb.mp (hO vo)
    refine ⟨g,bm gb,build R ht ci co (fun _ h => (mem_nb.mp (hI h)).2) (fun _ h => (out h).2)
      (toG pz).2 (mem_sdiff.mp pz).2 (fun h => nx (bm (out h).1) (toG pz).1) supply ?_⟩
    intro x hx'
    obtain ⟨xz,px⟩ := mem_nb.mp hx'
    have xX := (toG xz).1
    exact ⟨(mem_sdiff.mp xz).2,fun h => nx (bm (out h).1) xX,fun e => nx (bm gb) (e ▸ xX),px⟩

/-- Free one vertex z while applying the round-13 marked-pair theorem.
T specifies the orientation of the new leaf. -/
private theorem reserve_one {T R : V → V → Prop} (ht : Tournament R) (hT : Tournament T)
    (i k : ℕ) (pos : 0 < i) (M : Finset V) (hm : 4 ≤ M.card)
    (size : 2*i+4+(2*k-1) ≤ Fintype.card V) :
    ∃ z g : V, g ∈ M ∧ T z g ∧ MixedCentre.At R i k (fun v => v ≠ z) g := by
  classical
  obtain ⟨z,_,_,many⟩ := degrees_on T hT M 0 2 (by omega)
  obtain ⟨a,ha,b,hb,ne⟩ := one_lt_card.mp many
  obtain ⟨am,za⟩ := mem_nb.mp ha
  obtain ⟨bm,zb⟩ := mem_nb.mp hb
  have az := ((hT _ _).mp za).1.symm
  have bz := ((hT _ _).mp zb).1.symm
  let A : Finset V := {z,a,b}
  have ca : A.card = 3 := by
    simp [A,card_insert_of_not_mem,ne,az.symm,bz.symm]
  have room : 2*i+1+(2*k-1) ≤ Aᶜ.card := by rw [card_compl,ca]; omega
  have as' : a ∉ Aᶜ := by simp [A]
  have bs : b ∉ Aᶜ := by simp [A]
  have avoid : ∀ v ∈ Aᶜ, v ≠ z := by intro v hv e; subst v; simp [A] at hv
  have copies : MixedCentre.At R i k (fun v => v ≠ z) a ∨ MixedCentre.At R i k (fun v => v ≠ z) b := by
    by_cases ab : R a b
    · exact MixedCentre.marked_pair R ht i k pos _ Aᶜ a b ab az bz as' bs avoid room
    · exact (MixedCentre.marked_pair R ht i k pos _ Aᶜ b a ((ht _ _).mpr ⟨ne.symm,ab⟩)
        bz az bs as' avoid room).symm
  rcases copies with ac | bc
  · exact ⟨z,a,am,za,ac⟩
  · exact ⟨z,b,bm,zb,bc⟩

/-- Four marks and one vertex above the previous two-mark threshold
suffice for either orientation. The two witnesses may differ. -/
theorem four_marks (R : V → V → Prop) (ht : Tournament R) (i k : ℕ) (pos : 0 < i)
    (M : Finset V) (hm : 4 ≤ M.card) (size : 2*i+4+(2*k-1) ≤ Fintype.card V) :
    (∃ g ∈ M, At R i k 1 0 g) ∧ (∃ g ∈ M, At R i k 0 1 g) := by
  classical
  constructor
  · obtain ⟨z,g,hg,zg,copy⟩ := reserve_one ht ht i k pos M hm size
    refine ⟨g,hg,{z},∅,by simp,by simp,by simp,?_,by simp,?_⟩
    · simpa using zg
    · simpa using copy
  · have rev : Tournament (fun x y => R y x) := fun x y => by simpa only [ne_comm] using ht y x
    obtain ⟨z,g,hg,gz,copy⟩ := reserve_one ht rev i k pos M hm size
    refine ⟨g,hg,∅,{z},by simp,by simp,by simp,by simp,?_,?_⟩
    · simpa using gz
    · simpa using copy

end SumnerLocal.MixedBrooms.Attachment

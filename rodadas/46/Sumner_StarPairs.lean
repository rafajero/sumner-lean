import Sumner_PivotScores

namespace SumnerLocal.ThreeArmBounds.StarPacking
open Finset MixedBrooms SinkExtension Attachment.Graft
open MixedBrooms.Attachment.Turn.Labels
open scoped BigOperators Classical

variable {V : Type} [Fintype V]

/-- The local score in a specified set, including or excluding the center. -/
noncomputable def deg (R : V → V → Prop) (S : Finset V) (z : V) :=
  (S.filter (R z)).card

theorem regular_of_cap (R : V → V → Prop) (ht : Tournament R) (S : Finset V)
    (k : ℕ) (size : S.card=2*k+1) (cap : ∀ z∈S, deg R S z≤k) :
    ∀ z∈S, deg R S z=k := by
  classical
  intro z hz
  by_contra hn
  have strict := sum_lt_sum cap ⟨z,hz,show deg R S z<k by have := cap z hz; omega⟩
  have total : 2*(∑ i ∈ S, deg R S i)=S.card*(S.card-1) := Pivot.internal_count R ht S
  simp only [sum_const,Nat.nsmul_eq_mul,size] at strict
  rw [size,show 2*k+1-1=2*k by omega,show (2*k+1)*(2*k)=2*((2*k+1)*k) by ac_rfl] at total
  omega

theorem degree_flip (R : V → V → Prop) (ht : Tournament R) (S : Finset V) {z : V}
    (hz : z∈S) : deg R S z + deg (fun u v => R v u) S z + 1 = S.card := by
  classical
  let A := S.filter (R z)
  let B := S.filter (fun v => R v z)
  have part : A∪B = S.erase z := by
    ext v
    by_cases e : v=z
    · subst v; simp [A,B,show ¬R z z from fun h => ((ht _ _).mp h).1 rfl]
    · by_cases zv : R z v
      · simp [A,B,e,zv,((ht _ _).mp zv).2]
      · simp [A,B,e,zv,(ht v z).mpr ⟨e,zv⟩]
  have apart : Disjoint A B := disjoint_left.mpr (fun v a b =>
    ((ht _ _).mp (mem_filter.mp a).2).2 (mem_filter.mp b).2)
  have count := congrArg Finset.card part
  rw [card_union_of_disjoint apart,card_erase_of_mem hz] at count
  change A.card+B.card+1=S.card
  have := card_pos.mpr ⟨z,hz⟩
  omega

theorem deg_union (R : V → V → Prop) {A B : Finset V} (h : Disjoint A B) (z : V) :
    deg R (A∪B) z=deg R A z+deg R B z := by
  classical
  simp only [deg,filter_union]
  exact card_union_of_disjoint (h.mono (filter_subset _ _) (filter_subset _ _))

private theorem split_nine (P : V → V → Prop) (ht : Tournament P)
    (nine : Fintype.card V=9) :
    ∃ (x : V) (L S : Finset V), L.card=3 ∧ (∀ t∈L,P x t) ∧
      x∉S ∧ Disjoint L S ∧ S.card=5 ∧ ¬∀ a∈S, deg P S a=2 := by
  classical
  by_contra failure
  have rigid (x : V) (A K : Finset V) (ax : ∀ a∈A,P x a) (sub : K⊆A)
      (sizes : A.card=K.card+3) (a : V) (ha : a∈K) :
      deg P (insert x A)ᶜ a + deg P K a=2 := by
    let B := (insert x A)ᶜ
    have nx : x∉A := fun h => ((ht _ _).mp (ax _ h)).1 rfl
    have apart : Disjoint B K := disjoint_left.mpr (fun v vb vk =>
      (mem_compl.mp vb) (mem_insert_of_mem (sub vk)))
    have bc : B.card=9-(A.card+1) := by rw [show B=(insert x A)ᶜ from rfl,card_compl,card_insert_of_not_mem nx,nine]
    have leA : A.card+1≤9 := by
      have h := card_le_univ (insert x A); rwa [card_insert_of_not_mem nx,nine] at h
    have sz : (B∪K).card=5 := by rw [card_union_of_disjoint apart,bc]; omega
    have allreg : ∀ v∈B∪K, deg P (B∪K) v=2 := by
      by_contra irregular
      apply failure
      refine ⟨x,A\K,B∪K,?_,fun v hv => ax _ (mem_sdiff.mp hv).1,?_,?_,sz,irregular⟩
      · rw [card_sdiff sub]; omega
      · intro h
        rcases mem_union.mp h with h|h
        · exact (mem_compl.mp h) (mem_insert_self _ _)
        · exact nx (sub h)
      · apply disjoint_left.mpr
        intro v vl vs
        rcases mem_union.mp vs with vb|vk
        · exact (mem_compl.mp vb) (mem_insert_of_mem (mem_sdiff.mp vl).1)
        · exact (mem_sdiff.mp vl).2 vk
    rw [← deg_union P apart]
    exact allreg _ (mem_union_right _ ha)
  by_cases high : ∃ x, 5≤deg P univ x
  · obtain ⟨x,dx⟩ := high
    obtain ⟨A,sa,ca⟩ := le_card_iff_exists_subset_card.mp dx
    have ax (a) (ha : a∈A) := (mem_filter.mp (sa ha)).2
    obtain ⟨a,ha,di,do'⟩ := Attachment.degrees_on P ht A 1 1 (by omega)
    change 1≤(A.filter (fun v => P v a)).card at di
    change 1≤(A.filter (P a)).card at do'
    obtain ⟨u,hu⟩ := card_pos.mp (by omega : 0<(A.filter (fun v => P v a)).card)
    obtain ⟨v,hv⟩ := card_pos.mp (by omega : 0<(A.filter (P a)).card)
    obtain ⟨ua,ua'⟩ := mem_filter.mp hu
    obtain ⟨va,av⟩ := mem_filter.mp hv
    have nu := ((ht _ _).mp ua').1.symm
    have nv := ((ht _ _).mp av).1
    have no : ¬P a a := fun h => ((ht a a).mp h).1 rfl
    have hu' := rigid x A {a,u} ax (insert_subset ha (singleton_subset_iff.mpr ua)) (by simp [nu,ca]) a (by simp)
    have hv' := rigid x A {a,v} ax (insert_subset ha (singleton_subset_iff.mpr va)) (by simp [nv,ca]) a (by simp)
    simp [deg,filter_insert,filter_singleton,no,((ht _ _).mp ua').2] at hu'
    simp [deg,filter_insert,filter_singleton,no,av] at hv'
    omega
  · have reg := regular_of_cap P ht univ 4 (by simp [nine]) (fun z _ => by
      by_contra! h; exact high ⟨z,h⟩)
    obtain ⟨x,_⟩ := card_pos.mp (show 0<(univ : Finset V).card by simp [nine])
    let A := univ.filter (P x)
    let B := (insert x A)ᶜ
    have ca : A.card=4 := reg x (mem_univ _)
    have ax (a) (ha : a∈A) := (mem_filter.mp ha).2
    have alltwo (a) (ha : a∈A) : deg P A a=2 := by
      have aa : ¬P a a := fun h => ((ht _ _).mp h).1 rfl
      have ma := rigid x A {a} ax (by simpa using ha) (by simp [ca]) a (by simp)
      have db : deg P B a=2 := by simpa [deg,B,filter_singleton,aa] using ma
      have whole := reg a (mem_univ _)
      have d := deg_union P (show Disjoint (insert x A) B from disjoint_compl_right) a
      rw [show insert x A∪B=univ from union_compl _] at d
      have same : deg P (insert x A) a=deg P A a := by simp [deg,filter_insert,((ht _ _).mp (ax _ ha)).2]
      omega
    have total := Pivot.internal_count P ht A
    change 2*(∑ i ∈ A, deg P A i)=A.card*(A.card-1) at total
    rw [sum_congr rfl alltwo,sum_const,Nat.nsmul_eq_mul,ca] at total
    omega

/-- After choosing three leaves at the first center, leave a five-set with
a vertex of degree at least three in the independently prescribed direction. -/
theorem choose_pair (R : V → V → Prop) (ht : Tournament R) (b e : Bool)
    (nine : Fintype.card V=9) :
    ∃ (x : V) (L S : Finset V), L.card=3 ∧ (∀ t∈L,orient R b x t) ∧
      x∉S ∧ Disjoint L S ∧ ∃ y∈S, 3≤deg (orient R e) S y := by
  obtain ⟨x,L,S,cL,first,xs,ls,cS,irreg⟩ := split_nine _ (orient_law ht b) nine
  refine ⟨x,L,S,cL,first,xs,ls,?_⟩
  by_contra miss
  have cap : ∀ z∈S, deg (orient R e) S z ≤ 2 := by
    intro z hz; by_contra! h; exact miss ⟨z,hz,h⟩
  have reg := regular_of_cap _ (orient_law ht e) S 2 cS cap
  apply irreg
  intro a ha
  have rega := reg a ha
  have flip := degree_flip R ht S ha
  have pos : orient R true = R := rfl
  have neg : orient R false = fun u v => R v u := rfl
  cases b <;> cases e <;> simp only [pos,neg] at rega ⊢ <;> omega

end SumnerLocal.ThreeArmBounds.StarPacking

import Sumner_LeafReserve89

namespace SumnerLocal.ThreeArmBounds.Pivot.Round90
open Finset MixedBrooms SinkExtension Attachment.Graft Round86 Round87 Round89
open scoped Classical
variable {V : Type} [Fintype V]

/-- Three pairwise intersecting triples covering seven points meet in a point. -/
theorem common_point (A B C : Finset V) (a : A.card=3) (b : B.card=3) (c : C.card=3)
    (big : 7 ≤ ((A ∪ B) ∪ C).card) (ab : (A ∩ B).Nonempty) (ac : (A ∩ C).Nonempty)
    (bc : (B ∩ C).Nonempty) : ∃ t ∈ A, t ∈ B ∧ t ∈ C := by
  obtain ⟨u,hu⟩ := ac
  obtain ⟨v,hv⟩ := bc
  obtain ⟨ua,uc⟩ := mem_inter.mp hu
  obtain ⟨vb,vc⟩ := mem_inter.mp hv
  by_cases eq : u=v
  · exact ⟨u,ua,eq ▸ vb,uc⟩
  have sub : ({u,v} : Finset V) ⊆ (A ∪ B) ∩ C := by
    intro x hx
    simp only [mem_insert,mem_singleton] at hx
    rcases hx with rfl|rfl
    · exact mem_inter.mpr ⟨mem_union_left _ ua,uc⟩
    · exact mem_inter.mpr ⟨mem_union_right _ vb,vc⟩
  have le := card_le_card sub
  rw [card_pair eq] at le
  have one := card_pos.mpr ab
  have e := card_union_add_card_inter A B
  have f := card_union_add_card_inter (A ∪ B) C
  omega

/-- Every outsider that beats t also beats a second member of this four-set. -/
theorem four_at_center {T : V → V → Prop} (tour : Tournament T)
    {P : Finset V} (seven : P.card=7) (cover : CoversPairs T P) {t : V} (ht : t ∈ P)
    (outside : ∀ x ∉ P, T x t) :
    ∃ Z : Finset V, Z.card=4 ∧ Z⊆P ∧ ∀ x ∉ Z, 2 ≤ (Z.filter (T x)).card := by
  let S := successors T P t
  let Z := insert t S
  have nt : t ∉ S := fun h => ((tour _ _).mp (mem_succ.mp h).2).1 rfl
  refine ⟨Z,?_,?_,?_⟩
  · change (insert t S).card=4
    rw [card_insert_of_not_mem nt,(seven_scores tour seven cover ht).1]
  · exact insert_subset ht (fun _ h => (mem_succ.mp h).1)
  · intro x hx
    have xt : x ≠ t := fun eq => hx (eq ▸ mem_insert_self t S)
    have edge : T x t := by
      by_cases xp : x∈P
      · exact (tour _ _).mpr ⟨xt,fun tx => hx (mem_insert_of_mem (mem_succ.mpr ⟨xp,tx⟩))⟩
      · exact outside x xp
    obtain ⟨v,hv,xv,tv⟩ := cover x t xt
    have sub : ({t,v} : Finset V) ⊆ Z.filter (T x) := by
      intro y hy
      simp only [mem_insert,mem_singleton] at hy
      rcases hy with rfl|rfl
      · exact mem_filter.mpr ⟨mem_insert_self _ _,edge⟩
      · exact mem_filter.mpr ⟨mem_insert_of_mem (mem_succ.mpr ⟨hv,tv⟩),xv⟩
    simpa [card_pair ((tour _ _).mp tv).1] using card_le_card sub

/-- At equality either six internal sites work for three leaves or four
internal sites work for two. The cut argument is uniform in host order. -/
theorem cut_at_most_twelve {T : V → V → Prop} (tour : Tournament T) {P : Finset V}
    (seven : P.card=7) (cover : CoversPairs T P)
    (cut : (∑ x ∈ univ \ P, (P.filter (fun y => T y x)).card) ≤ 12) :
    (∃ t ∈ P, ∀ x ∉ P.erase t, 3 ≤ ((P.erase t).filter (T x)).card) ∨
    ∃ Z : Finset V, Z.card=4 ∧ Z⊆P ∧ ∀ x ∉ Z, 2 ≤ (Z.filter (T x)).card := by
  by_cases easy : ∃ t ∈ P, ∀ x ∉ P.erase t, 3 ≤ ((P.erase t).filter (T x)).card
  · exact Or.inl easy
  right
  let U := univ \ P
  let B := U.filter (fun x => (P.filter (T x)).card=3)
  let d := fun x => (P.filter (fun y => T y x)).card
  have fail := fun t ht h => easy ⟨t,ht,h⟩
  have lo : 3 ≤ B.card := three_external tour seven cover fail
  have part (x : V) (hx : x∈U) : d x = P.card - (P.filter (T x)).card := by
    have eq : P.filter (fun y => T y x) = P \ P.filter (T x) := by
      ext y; simp only [mem_filter,mem_sdiff]
      constructor
      · rintro ⟨hy,e⟩; exact ⟨hy,fun q => ((tour _ _).mp e).2 q.2⟩
      · rintro ⟨hy,h⟩; exact ⟨hy,(tour _ _).mpr ⟨fun eq => (mem_sdiff.mp hx).2 (eq ▸ hy),fun e => h ⟨hy,e⟩⟩⟩
    change (P.filter _).card=_
    rw [eq,card_sdiff (filter_subset _ _)]
  have sub : B⊆U := filter_subset _ _
  have sumB : (∑ x ∈ B, d x)=B.card*4 := by
    calc
      _ = ∑ _x ∈ B, 4 := sum_congr rfl fun x hx => by
        rw [part x (sub hx),seven,(mem_filter.mp hx).2]
      _ = _ := by simp
  have total := sum_sdiff sub (f:=d)
  change (∑ x ∈ U, d x) ≤ 12 at cut
  rw [sumB] at total
  have eqB : B.card=3 := by omega
  have zero : (∑ x ∈ U \ B, d x)=0 := by omega
  obtain ⟨a,b,c,ab,ac,bc,enum⟩ := card_eq_three.mp eqB
  let S := fun x => P.filter (T x)
  have size (x : V) (hx : x∈B) : (S x).card=3 := (mem_filter.mp hx).2
  have covered : P ⊆ (S a ∪ S b) ∪ S c := by
    intro t ht
    obtain ⟨x,hx,sz,edge⟩ := not_not.mp (fun no => fail t ht ((erase_reserve_iff tour seven cover ht).mpr no))
    have xb : x∈B := mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,hx⟩,sz⟩
    rw [enum] at xb
    simp only [mem_insert,mem_singleton] at xb
    have tm : t∈S x := mem_filter.mpr ⟨ht,edge⟩
    rcases xb with rfl|rfl|rfl
    · exact mem_union_left _ (mem_union_left _ tm)
    · exact mem_union_left _ (mem_union_right _ tm)
    · exact mem_union_right _ tm
  have pairs (i j : V) (ne : i ≠ j) : (S i ∩ S j).Nonempty := by
    obtain ⟨v,hv,iv,jv⟩ := cover i j ne
    exact ⟨v,mem_inter.mpr ⟨mem_filter.mpr ⟨hv,iv⟩,mem_filter.mpr ⟨hv,jv⟩⟩⟩
  obtain ⟨t,ta,tb,tc⟩ := common_point _ _ _ (size a (by simp [enum])) (size b (by simp [enum]))
    (size c (by simp [enum])) (seven ▸ card_le_card covered) (pairs a b ab) (pairs a c ac) (pairs b c bc)
  apply four_at_center tour seven cover (mem_filter.mp ta).1
  intro x hx
  by_cases xb : x∈B
  · rw [enum] at xb
    simp only [mem_insert,mem_singleton] at xb
    rcases xb with rfl|rfl|rfl
    · exact (mem_filter.mp ta).2
    · exact (mem_filter.mp tb).2
    · exact (mem_filter.mp tc).2
  · have xu : x ∈ U := mem_sdiff.mpr ⟨mem_univ _,hx⟩
    have dz := (sum_eq_zero_iff_of_nonneg (fun i _ => Nat.zero_le (d i))).mp zero x (mem_sdiff.mpr ⟨xu,xb⟩)
    apply (tour _ _).mpr
    refine ⟨fun eq => hx (eq ▸ (mem_filter.mp ta).1),fun tx => ?_⟩
    have pos : 0 < d x := card_pos.mpr ⟨t,mem_filter.mpr ⟨(mem_filter.mp ta).1,tx⟩⟩
    omega

set_option linter.hashCommand false
#print axioms common_point
#print axioms four_at_center
#print axioms cut_at_most_twelve
end SumnerLocal.ThreeArmBounds.Pivot.Round90

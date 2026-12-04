import Sumner_PacketEmbedding

namespace SumnerLocal.ThreeArmBounds.DoubleStar
open Finset MixedBrooms
open MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed
open scoped Classical
variable {V : Type} [Fintype V]

/-- A central arc x→y, k other out-neighbors of x, and k other in-neighbors
of y. The two leaf sets are disjoint. The tournament law excludes loops. -/
def Present (R : V → V → Prop) (k : ℕ) : Prop := ∃ x y : V, ∃ L I : Finset V,
  R x y ∧ L.card=k ∧ I.card=k ∧ Disjoint L I ∧
    (∀ z ∈ L, R x z ∧ z≠y) ∧ (∀ z ∈ I, R z y ∧ z≠x)

private theorem high (R : V → V → Prop) (ht : Tournament R) (S : Finset V) (k : ℕ)
    (enough : 2*k-1<S.card) :
    ∃ x ∈ S, k ≤ (S.filter (R x)).card := by
  obtain ⟨x,hx,_,out⟩ := Attachment.degrees_on R ht S 0 k (by simpa using enough)
  exact ⟨x,hx,out⟩

/-- The balanced opposite double star on 2k+2 vertices embeds in every
tournament on at least 4k vertices for k≥2. -/
theorem upper (R : V → V → Prop) (ht : Tournament R) (k : ℕ) (hk : 2≤k)
    (room : 4*k≤Fintype.card V) : Present R k := by
  classical
  by_cases large : ∃ x, 2*k+1≤(nb R x).card
  · obtain ⟨x,dx⟩ := large
    let S := nb R x
    obtain ⟨y,hy,degree⟩ := high (rev R) (tournament_reverse ht) S k (by dsimp [S]; omega)
    obtain ⟨I,si,ci⟩ := le_card_iff_exists_subset_card.mp degree
    have sub : I ⊆ S.erase y := by
      intro z hz
      obtain ⟨zs,zy⟩ := mem_filter.mp (si hz)
      exact mem_erase.mpr ⟨((ht z y).mp zy).1,zs⟩
    have fit : k ≤ ((S.erase y) \ I).card := by
      rw [card_sdiff sub,card_erase_of_mem hy,ci]; change k ≤ (nb R x).card-1-k; omega
    obtain ⟨L,sl,cl⟩ := le_card_iff_exists_subset_card.mp fit
    refine ⟨x,y,L,I,(mem_nb _ _ _).mp hy,cl,ci,
      disjoint_left.mpr (fun z zl => (mem_sdiff.mp (sl zl)).2),?_,?_⟩
    · intro z hz
      obtain ⟨ne,sz⟩ := mem_erase.mp (mem_sdiff.mp (sl hz)).1
      exact ⟨(mem_nb _ _ _).mp sz,ne⟩
    · intro z hz
      obtain ⟨sz,zy⟩ := mem_filter.mp (si hz)
      exact ⟨zy,((ht x z).mp ((mem_nb _ _ _).mp sz)).1.symm⟩
  · obtain ⟨x,_,degree⟩ := high R ht univ (2*k) (by rw [card_univ]; omega)
    let S := nb R x
    have dx : 2*k≤S.card := degree
    obtain ⟨y,hy,dy⟩ := high R ht S k (by omega)
    obtain ⟨L,sl,cl⟩ := le_card_iff_exists_subset_card.mp dy
    have sum := RootDegrees.degree_total R ht y
    have small : (nb R y).card < 2*k+1 := Nat.lt_of_not_le (fun e => large ⟨y,e⟩)
    have er := pred_card_le_card_erase (s:=nb (rev R) y) (a:=x)
    have fit : k ≤ ((nb (rev R) y).erase x).card := by omega
    obtain ⟨I,si,ci⟩ := le_card_iff_exists_subset_card.mp fit
    refine ⟨x,y,L,I,(mem_nb _ _ _).mp hy,cl,ci,?_,?_,?_⟩
    · apply disjoint_left.mpr
      intro z zl zi
      exact ((ht y z).mp (mem_filter.mp (sl zl)).2).2
        ((mem_nb (rev R) y z).mp (mem_erase.mp (si zi)).2)
    · intro z hz
      obtain ⟨sz,yz⟩ := mem_filter.mp (sl hz)
      exact ⟨(mem_nb _ _ _).mp sz,((ht y z).mp yz).1.symm⟩
    · intro z hz
      obtain ⟨ne,zy⟩ := mem_erase.mp (si hz)
      exact ⟨(mem_nb (rev R) y z).mp zy,ne⟩

/-- Quadratic-residue tournament on seven vertices. -/
def paley (a b : Fin 7) : Prop :=
  let d := (b.val+7-a.val)%7
  d=1 ∨ d=2 ∨ d=4

instance : DecidableRel paley := fun a b => by unfold paley; infer_instance

theorem paley_law : Tournament paley := by unfold Tournament; decide

theorem three_slots (a b : Fin 7) (ab : paley a b) :
    (((univ.filter (paley a)).erase b) ∪ ((univ.filter (fun z => paley z b)).erase a)).card=3 := by
  revert ab b a; decide

theorem seven_fails : ¬ Present paley 2 := by
  classical
  rintro ⟨x,y,L,I,xy,cl,ci,dis,l,i⟩
  have sub : L ∪ I ⊆ ((univ.filter (paley x)).erase y) ∪
      ((univ.filter (fun z => paley z y)).erase x) := by
    intro z hz
    rcases mem_union.mp hz with hz|hz
    · obtain ⟨ok,ne⟩ := l _ hz
      exact mem_union_left _ (mem_erase.mpr ⟨ne,mem_filter.mpr ⟨mem_univ _,ok⟩⟩)
    · obtain ⟨ok,ne⟩ := i _ hz
      exact mem_union_right _ (mem_erase.mpr ⟨ne,mem_filter.mpr ⟨mem_univ _,ok⟩⟩)
  have bound := card_le_card sub
  rw [card_union_of_disjoint dis,cl,ci,three_slots x y xy] at bound
  omega

theorem exact_eight (N : ℕ) :
    (∀ {U : Type} [Fintype U] (R : U → U → Prop), Tournament R → N≤Fintype.card U →
      Present R 2) ↔ 8≤N := by
  refine ⟨fun h => ?_,fun n _ _ R ht size => upper R ht 2 (by decide) (by omega)⟩
  by_contra! small
  exact seven_fails (h paley paley_law (by rw [Fintype.card_fin]; omega))

end SumnerLocal.ThreeArmBounds.DoubleStar

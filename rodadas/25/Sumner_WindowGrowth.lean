import Sumner_TailFamily

namespace SumnerLocal.MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed.SecondSite.Interior
open Finset Graft Tail

/-- Skeleton labels 0 and 1 are interchangeable leaves pointing to 2.
A four-vertex mixed star will be attached at label 0. -/
structure Window (k : ℕ) where
  edges : List (Fin (k+3) × Fin (k+3))
  tip : Fin (k+3)
  first : ((0,2) : Fin (k+3) × Fin (k+3)) ∈ edges

def Fits {k : ℕ} (W : Window k) {V : Type} (R : V → V → Prop) (e : Fin (k+3) → V) : Prop :=
  ∀ i j, (i,j) ∈ W.edges → R (e i) (e j)

noncomputable def branch {k : ℕ} (W : Window k) : Shape :=
  ⟨Fin (k+3) ⊕ Fin 4,inferInstance,.inl W.tip,fun i j =>
    (∃ a b, i = .inl a ∧ j = .inl b ∧ (a,b) ∈ W.edges) ∨
    (i,j) ∈ [(.inl 0,.inr 0),(.inr 1,.inr 0),(.inr 2,.inr 0),(.inr 0,.inr 3)]⟩

theorem pack {k : ℕ} (W : Window k) {V : Type} {R : V → V → Prop} (f : (branch W).Nodes ↪ V)
    (sk : Fits W R (fun i => f (.inl i))) (pc : R (f (.inl 0)) (f (.inr 0)))
    (ac : R (f (.inr 1)) (f (.inr 0))) (bc : R (f (.inr 2)) (f (.inr 0)))
    (cz : R (f (.inr 0)) (f (.inr 3))) :
    ∀ i j, (branch W).arc i j → R (f i) (f j) := by
  rintro i j (⟨a,b,rfl,rfl,edge⟩|side)
  · exact sk a b edge
  · simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at side
    rcases side with h|h|h|h <;> obtain ⟨rfl,rfl⟩ := h <;> assumption

def Scaffold {k : ℕ} (W : Window k) : Prop :=
  ∀ (V : Type) [Fintype V] (R : V → V → Prop), Tournament R →
    ∀ (M : Finset V) (r : ℕ), r+(k+3) ≤ M.card →
    ∃ (e : Fin (k+3) ↪ V) (L : List V), Fits W R e ∧ R (e 1) (e 0) ∧
      L.length = r ∧ L.Nodup ∧ (∀ i, e i ∈ M ∧ e i ∉ L) ∧
      (∀ x ∈ L, x ∈ M) ∧ List.Chain R (e W.tip) L

theorem median_marks {V : Type} [Fintype V] (R : V → V → Prop) (M : Finset V) (n : ℕ)
    (room : n ≤ M.card) : ∃ K : List V, K.length = n ∧ K.Nodup ∧
      (∀ x ∈ K, x ∈ M) ∧ Median.Best R K := by
  classical
  obtain ⟨A,sub,sz⟩ := le_card_iff_exists_subset_card.mp room
  obtain ⟨K,perm,best⟩ := Median.best_exists R A.toList
  exact ⟨K,by simpa [sz] using perm.length_eq,perm.nodup_iff.mpr A.nodup_toList,
    fun x hx => sub (by simpa using perm.mem_iff.mp hx),best⟩

private theorem reserved {k : ℕ} (W : Window k) {V : Type} [Fintype V] (R : V → V → Prop) (ht : Tournament R)
    (e : Fin (k+3) ↪ V) (L : List V) (sk : Fits W R e) (yp : R (e 1) (e 0))
    (apart : ∀ i, e i ∉ L) (many : L.length+k+6 ≤ (nb R (e 0)).card) :
    ∃ f : (branch W).Nodes ↪ V, f (branch W).root = e W.tip ∧ (∀ i j, (branch W).arc i j → R (f i) (f j)) ∧
      ∀ i, f i ∉ L := by
  classical
  let B := nb R (e 0)
  let U := univ.image e
  let D := (B \ U) \ L.toFinset
  have sub : B ∩ U ⊆ ((univ.erase (0 : Fin (k+3))).erase 1).image e := by
    intro z hz; obtain ⟨zb,zu⟩ := mem_inter.mp hz
    obtain ⟨i,_,rfl⟩ := mem_image.mp zu
    have pi := (mem_nb R (e 0) (e i)).mp zb
    refine mem_image.mpr ⟨i,mem_erase.mpr ⟨?_,mem_erase.mpr ⟨?_,mem_univ _⟩⟩,rfl⟩
    · rintro rfl; exact ((ht _ _).mp yp).2 pi
    · rintro rfl; exact ((ht _ _).mp pi).1 rfl
  have cap : (B ∩ U).card ≤ k+1 :=
    (card_le_card sub).trans (card_image_le.trans_eq (by
      have ne : (1 : Fin (k+3)) ≠ 0 := by intro h; have := congrArg Fin.val h; simp at this
      simp [card_erase_of_mem,ne]))
  have enough : 5 ≤ D.card := by
    have := card_sdiff_add_card_inter B U
    have := card_sdiff_add_card_inter (B \ U) L.toFinset
    have := (card_le_card (inter_subset_right (B \ U) L.toFinset)).trans L.toFinset_card_le
    change L.length+k+6 ≤ B.card at many
    change 5 ≤ ((B \ U) \ L.toFinset).card; omega
  obtain ⟨c,hc,h₁,h₂⟩ := degrees_on R ht D 2 1 (by omega)
  obtain ⟨a,ha,b,hb,ab⟩ := one_lt_card.mp h₁
  obtain ⟨z,hz⟩ := card_pos.mp h₂
  obtain ⟨ad,ac⟩ := mem_filter.mp ha
  obtain ⟨bd,bc⟩ := mem_filter.mp hb
  obtain ⟨zd,cz⟩ := mem_filter.mp hz
  have az : a ≠ z := fun eq => ((ht _ _).mp cz).2 (eq ▸ ac)
  have bz : b ≠ z := fun eq => ((ht _ _).mp cz).2 (eq ▸ bc)
  let q : Fin 4 ↪ V := ⟨[c,a,b,z].get,List.nodup_iff_injective_get.mp (by
    simp [List.nodup_cons,((ht _ _).mp ac).1.symm,((ht _ _).mp bc).1.symm,((ht _ _).mp cz).1,ab,az,bz])⟩
  have qd (i : Fin 4) : q i ∈ D := by
    have h : q i ∈ [c,a,b,z] := List.get_mem _ _ _
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with he|he|he|he <;> rw [he] <;> assumption
  let f := combine e q (by
    intro i j eq; apply (mem_sdiff.mp (mem_sdiff.mp (qd j)).1).2
    exact mem_image.mpr ⟨i,mem_univ _,eq⟩)
  have pc : R (e 0) c := (mem_nb _ _ _).mp (mem_sdiff.mp (mem_sdiff.mp hc).1).1
  refine ⟨f,rfl,pack W f sk pc ac bc cz,?_⟩
  · intro i; cases i with
    | inl i => exact apart i
    | inr i => exact fun hi => (mem_sdiff.mp (qd i)).2 (List.mem_toFinset.mpr hi)


private theorem degree_sum {V : Type} [Fintype V] (R : V → V → Prop) (ht : Tournament R) (x : V) :
    (nb R x).card + (nb (rev R) x).card + 1 = Fintype.card V := by
  classical
  have part : (nb R x)ᶜ = insert x (nb (rev R) x) := by
    ext v; simp only [mem_compl,mem_insert,mem_nb]
    by_cases eq : v=x
    · subst v; simp [show ¬ R x x from fun h => ((ht _ _).mp h).1 rfl]
    · simp [eq,rev,ht v x]
  have no : x ∉ nb (rev R) x := fun h => ((ht _ _).mp ((mem_nb (rev R) _ _).mp h)).1 rfl
  have hc := congrArg Finset.card part
  rw [card_compl,card_insert_of_not_mem no] at hc
  have := (nb R x).card_le_univ; omega

def HighCase {k : ℕ} (W : Window k) : Prop :=
  ∀ (V : Type) [Fintype V] (R : V → V → Prop), Tournament R → ∀ b t, R b t →
    k+2 ≤ (nb (rev R) b).card → 2*k+8 ≤ Fintype.card V → Copy (branch W) V R t

/-- A certified window of size k+3 works with any number of further tip extensions. -/
theorem upper {k : ℕ} (W : Window k) (window : Scaffold W) (large : HighCase W) (r : ℕ) :
    Guaranteed (Copy (grow (branch W) r)) (r+(k+3)) (2*r+2*k+8) := by
  induction r with
  | zero =>
    classical
    intro V _ R ht M hm room
    obtain ⟨e,L,sk,yp,len,_,inside,_,_⟩ := window V R ht M 0 hm
    by_cases big : k+2 ≤ (nb (rev R) (e 0)).card
    · exact ⟨e 2,(inside 2).1,large V R ht _ _ (sk 0 2 W.first) big (by omega)⟩
    · have deg := degree_sum R ht (e 0)
      obtain ⟨f,root,arcs,_⟩ := reserved W R ht e L sk yp (fun i => (inside i).2) (by omega)
      exact ⟨e W.tip,(inside W.tip).1,f,root,arcs⟩
  | succ r ih =>
    classical
    intro V _ R ht M hm room
    by_cases big : ∃ v ∈ M, r+(k+3) ≤ (nb (rev R) v).card
    · obtain ⟨v,vm,deg⟩ := big
      exact ⟨v,vm,Tail.high ih R ht v deg (by omega)⟩
    · obtain ⟨e,L,sk,yp,len,nd,inside,tailM,path⟩ := window V R ht M (r+1) hm
      have small : (nb (rev R) (e 0)).card < r+(k+3) :=
        Nat.lt_of_not_ge (fun h => big ⟨e 0,(inside 0).1,h⟩)
      have deg := degree_sum R ht (e 0)
      obtain ⟨f,root,arcs,free⟩ := reserved W R ht e L sk yp (fun i => (inside i).2) (by omega)
      obtain ⟨w,wm,cp⟩ := Tail.follow R L (branch W) f arcs nd free (root ▸ path)
      rw [len] at cp; rw [root] at wm
      exact ⟨w,(List.mem_cons.mp wm).elim (fun eq => eq ▸ (inside W.tip).1) (tailM _),cp⟩

end SumnerLocal.MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed.SecondSite.Interior

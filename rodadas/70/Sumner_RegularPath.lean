import Sumner_BilateralFork
import Sumner_FourVertexPath

namespace SumnerLocal.ThreeArmBounds.Pivot.FourVertexPath
open Finset MixedBrooms SinkExtension Attachment.Graft BranchJoin BilateralFork
open MixedBrooms.Attachment.Turn.Labels
open MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed
open scoped Classical

private theorem four_cases (i : Fin 4) : i=0 ∨ i=1 ∨ i=2 ∨ i=3 := by
  have h : ∀ j : Fin 4,j=0 ∨ j=1 ∨ j=2 ∨ j=3 := by decide
  exact h i

private theorem outside {V : Type} [DecidableEq V] (A B : Finset V) (n : B.card<A.card) :
    ∃ x ∈ A, x ∉ B := by
  obtain ⟨x,hx⟩ := card_pos.mp (show 0<(A\B).card by have := le_card_sdiff B A; omega)
  exact ⟨x,(mem_sdiff.mp hx).1,(mem_sdiff.mp hx).2⟩

private structure Local {V : Type} (R : V → V → Prop) (L : Finset V) (w : Word)
    (root : Fin 4) (r : ℕ) where
  pivot : V
  member : pivot ∈ L
  labels : Fin 4 ↪ V
  inside : ∀ i,labels i ∈ L
  apart : ∀ i,labels i ≠ pivot
  arcs : ∀ i j,Path w i j → R (labels i) (labels j)
  attach : R (labels root) pivot
  spare : r=0 ∨ ∃ i,R pivot (labels i)

private def directed (b : Bool) (x y i j : Fin 4) : Prop :=
  if b then i=x ∧ j=y else i=y ∧ j=x

private def shape (fork a b c : Bool) (i j : Fin 4) : Prop :=
  directed a 0 1 i j ∨ directed b (if fork then 0 else 1) 2 i j ∨ directed c 2 3 i j

private def positions (root : Fin 4) : Fin 4 → Fin 4 :=
  match root.val with
  | 0 => ([0,1,2,3] : List (Fin 4)).get
  | 1 => ([1,0,2,3] : List (Fin 4)).get
  | 2 => ([3,2,0,1] : List (Fin 4)).get
  | _ => ([3,2,1,0] : List (Fin 4)).get

private theorem layouts : ∀ root : Fin 4, ∀ w : Word, Function.Injective (positions root) ∧
    positions root root=0 ∧ ∃ fork a b c : Bool,
       ∀ i j,Path w i j → shape fork a b c (positions root i) (positions root j) := by
  intro root w
  rcases four_cases root with rfl|rfl|rfl|rfl
  all_goals refine ⟨by decide,by decide,?_⟩
  · refine ⟨false,w.1,w.2.1,w.2.2,?_⟩
    rcases w with ⟨a,b,c⟩; cases a <;> cases b <;> cases c <;> unfold Path shape directed <;> decide
  · refine ⟨true,!w.1,w.2.1,w.2.2,?_⟩
    rcases w with ⟨a,b,c⟩; cases a <;> cases b <;> cases c <;> unfold Path shape directed <;> decide
  · refine ⟨true,w.2.2,!w.2.1,!w.1,?_⟩
    rcases w with ⟨a,b,c⟩; cases a <;> cases b <;> cases c <;> unfold Path shape directed <;> decide
  · refine ⟨false,!w.2.2,!w.2.1,!w.1,?_⟩
    rcases w with ⟨a,b,c⟩; cases a <;> cases b <;> cases c <;> unfold Path shape directed <;> decide

private theorem positiveLocal {V : Type} [Fintype V] (R : V → V → Prop) (ht : Tournament R)
    (L : Finset V) (root : Fin 4) (w : Word) (r : ℕ) (positive : 0<r)
    (size : 0<L.card) (outdeg : ∀ v ∈ L, StarPacking.deg R L v=r+3)
    (indeg : ∀ v ∈ L, StarPacking.deg (rev R) L v=r+3) : Nonempty (Local R L w root r) := by
  classical
  obtain ⟨inj,first,fork,a,b,c,model⟩ := layouts root w
  obtain ⟨z,zl,p,pl,u,ul,zp,pu,zu⟩ := marked_triangle R ht L a (by omega) size outdeg
  let B : Finset V := {z,p,u}
  have bc : B.card≤3 := by
    have h1 := card_insert_le z ({p,u} : Finset V)
    have h2 := card_insert_le p ({u} : Finset V)
    simp only [card_singleton] at h2
    dsimp [B]; omega
  have next (v : V) (vl : v ∈ L) (sign : Bool) :
      ∃ y ∈ L, y ∉ B ∧ orient R sign v y := by
    let S := L.filter (orient R sign v)
    have card : S.card=r+3 := by cases sign <;> first | exact indeg v vl | exact outdeg v vl
    obtain ⟨y,hy,band⟩ := outside S B (by omega)
    obtain ⟨yl,vy⟩ := mem_filter.mp hy
    exact ⟨y,yl,band,vy⟩
  let parent := if fork then z else u
  have hp : parent ∈ L := by cases fork <;> first | exact zl | exact ul
  obtain ⟨y,yl,yfree,by'⟩ := next parent hp b
  obtain ⟨x,xl,xfree,cx⟩ := next y yl c
  have clashY : y≠z ∧ y≠p ∧ y≠u := by simpa [B] using yfree
  have clashX : x≠z ∧ x≠p ∧ x≠u := by simpa [B] using xfree
  have znu := ((orient_law ht a _ _).mp zu).1
  have ynx := ((orient_law ht c _ _).mp cx).1
  let v : Fin 4 ↪ V := ⟨[z,u,y,x].get,List.nodup_iff_injective_get.mp (by
    simp [List.nodup_cons,znu,clashY.1.symm,clashY.2.2.symm,clashX.1.symm,clashX.2.2.symm,ynx])⟩
  have send (sign : Bool) (i j : Fin 4) (e : orient R sign (v i) (v j)) (k l) :
      directed sign i j k l → R (v k) (v l) := by
    cases sign <;> rintro ⟨rfl,rfl⟩ <;> exact e
  have hparent : orient R b (v (if fork then 0 else 1)) (v 2) := by
    cases fork <;> exact by'
  let f := (⟨positions root,inj⟩ : Fin 4 ↪ Fin 4).trans v
  have cover := Finite.surjective_of_injective inj
  obtain ⟨j,hj⟩ := cover 1
  refine ⟨⟨p,pl,f,?_,?_,?_,?_,Or.inr ⟨j,?_⟩⟩⟩
  · intro i; change v (positions root i) ∈ L
    rcases four_cases (positions root i) with h|h|h|h <;> rw [h]; exacts [zl,ul,yl,xl]
  · intro i; change v (positions root i) ≠ p
    rcases four_cases (positions root i) with h|h|h|h <;> rw [h]
    exacts [((ht _ _).mp zp).1,((ht _ _).mp pu).1.symm,clashY.2.1,clashX.2.1]
  · intro i j edge; rcases model i j edge with e|e|e
    exacts [send a 0 1 zu _ _ e,send b _ 2 hparent _ _ e,send c 2 3 cx _ _ e]
  · change R (v (positions root root)) p; rw [first]; exact zp
  · change R p (v (positions root j)); rw [hj]; exact pu

private theorem zeroLocal {V : Type} [Fintype V] (R : V → V → Prop) (ht : Tournament R)
    (L : Finset V) (root : Fin 4) (w : Word) (size : L.card=7)
    (outdeg : ∀ v ∈ L, StarPacking.deg R L v=3) : Nonempty (Local R L w root 0) := by
  classical
  obtain ⟨a,al,b,bl,c,cl,ab,bc,ca⟩ := marked_triangle R ht L false (by decide : 2≤3) (by omega) outdeg
  change R c a at ca
  let B : Finset V := {b,c}
  have cap : B.card≤2 := by simpa [B] using card_insert_le b ({c} : Finset V)
  let A := L.filter (R a)
  have ac : A.card=3 := outdeg a al
  obtain ⟨d,hd,nd⟩ := outside A B (by omega)
  obtain ⟨dl,ad⟩ := mem_filter.mp hd
  have dd : d≠b ∧ d≠c := by simpa [B] using nd
  let v : Fin 4 ↪ V := ⟨[a,b,c,d].get,List.nodup_iff_injective_get.mp (by
    simp [List.nodup_cons,((ht _ _).mp ab).1,((ht _ _).mp ca).1.symm,((ht _ _).mp ad).1,
      ((ht _ _).mp bc).1,dd.1.symm,dd.2.symm])⟩
  let S := univ.image v
  have sz : S.card=4 := by simp [S,card_image_of_injective _ v.injective]
  let pred : Fin 4 → Fin 4 := ([2,0,1,0] : List (Fin 4)).get
  have vl (i) : v i ∈ L := by rcases four_cases i with rfl|rfl|rfl|rfl; exacts [al,bl,cl,dl]
  have before (i) : R (v (pred i)) (v i) := by rcases four_cases i with rfl|rfl|rfl|rfl; exacts [ca,ab,bc,ad]
  obtain ⟨e,edges⟩ := spanning _ (tournament_pull ht v.injective) w
  let i := e root
  have inS (j : Fin 4) : v j ∈ S := mem_image.mpr ⟨j,mem_univ _,rfl⟩
  have neq := ((ht _ _).mp (before i)).1
  let allowed := (S.erase (v i)).erase (v (pred i))
  have ns : allowed.card=2 := by
    dsimp [allowed]; rw [card_erase_of_mem (mem_erase.mpr ⟨neq,inS _⟩),card_erase_of_mem (inS _),sz]
  let successors := L.filter (R (v i))
  have sc : successors.card=3 := outdeg _ (vl i)
  obtain ⟨p,hp,ex⟩ := outside successors allowed (by omega)
  obtain ⟨pl,ip⟩ := mem_filter.mp hp
  have ps : p ∉ S := fun member => ex (mem_erase.mpr ⟨fun eq =>
    ((ht _ _).mp (before i)).2 (eq ▸ ip),mem_erase.mpr ⟨((ht _ _).mp ip).1.symm,member⟩⟩)
  exact ⟨⟨p,pl,e.trans v,fun j => vl (e j),fun j h => ps (h ▸ inS (e j)),edges,ip,Or.inl rfl⟩⟩

/-- In the regular extreme the specified root can point to the pivot while
r other predecessors of that pivot stay free for the ordinary leaves. -/
theorem regular_path (root : Fin 4) (w : Word) (r : ℕ) :
    RegularCase (Padded (Path w) r) (roots root) (4+r) := by
  intro V _ R ht L size indeg
  classical
  have inc (v) (hv : v ∈ L) : StarPacking.deg (rev R) L v=r+3 := by have := indeg v hv; omega
  have out (v) (hv : v ∈ L) : StarPacking.deg R L v=r+3 := by
    have s := StarPacking.degree_flip R ht L hv
    have m := inc v hv
    change StarPacking.deg R L v + StarPacking.deg (rev R) L v + 1=L.card at s
    omega
  have placed : Nonempty (Local R L w root r) := by
    cases r with
    | zero => exact zeroLocal R ht L root w (by omega) out
    | succ r => exact positiveLocal R ht L root w _ (by omega) (by omega) out inc
  obtain ⟨P⟩ := placed
  let S := univ.image P.labels
  let I := L.filter (fun z => R z P.pivot)
  have nI : I.card=r+3 := inc P.pivot P.member
  have fits : r≤(I\S).card := by
    rcases P.spare with z|⟨j,pj⟩
    · omega
    · have inS : P.labels j ∈ S := mem_image.mpr ⟨j,mem_univ _,rfl⟩
      have nS : S.card=4 := by simp [S,card_image_of_injective _ P.labels.injective]
      have sub : I ∩ S ⊆ S.erase (P.labels j) := by
        intro k hk
        refine mem_erase.mpr ⟨?_,(mem_inter.mp hk).2⟩
        rintro rfl
        exact ((ht _ _).mp pj).2 (mem_filter.mp (mem_inter.mp hk).1).2
      have small := card_le_card sub
      rw [card_erase_of_mem inS,nS] at small
      have tot := card_sdiff_add_card_inter I S
      omega
  obtain ⟨T,sub,N⟩ := le_card_iff_exists_subset_card.mp fits
  let f := labels T N
  have data j := mem_sdiff.mp (sub (labels_mem T N j))
  have into j := mem_filter.mp (data j).1
  refine ⟨P.pivot,P.member,combine P.labels f (fun i j h =>
      (data j).2 (mem_image.mpr ⟨i,mem_univ _,h⟩)),?_,?_,?_,?_⟩
  · rintro (i|j); exacts [P.inside i,(into j).1]
  · rintro (i|j); exacts [P.apart i,((ht _ _).mp (into j).2).1]
  · rintro (i|i) (j|j) e <;> first | exact P.arcs _ _ e | exact e.elim
  · rintro (i|j) e
    · change i=root at e; subst i; exact P.attach
    · exact (into j).2

/-- A rooted four-vertex path can replace the incoming fork in the two-sided
criterion, retaining the order 2n−6 and the same right-branch budgets. -/
theorem four_saved {W : Type} [Fintype W] [DecidableEq W] (F : W → W → Prop) (x w : W)
    (nx : x≠w) (src : ∀ u, ¬F u w) (root : Fin 4) (word : Word) {B C r t : ℕ}
    (whole : Universal F B) (cut : Universal (RootSlack.Without F w) C)
    (fullRoom : B≤Fintype.card W+t) (cutRoom : C+2≤Fintype.card W+t)
    (hb : 4≤Fintype.card W+t) :
    Universal (Family (Path word) root F x r t) (2*(4+r+(Fintype.card W+t))-4) := by
  have path : Universal (Path word) 4 := by
    intro V _ R ht size
    obtain ⟨v⟩ := Function.Embedding.nonempty_of_card_le (α:=Fin 4) (β:=V) (by simpa using size)
    obtain ⟨g,edges⟩ := spanning _ (tournament_pull ht v.injective) word
    exact ⟨g.trans v,edges⟩
  have left : Universal (Padded (Path word) r) (4+r) := by
    intro V _ R ht size
    exact pad_bound (by exact @path) r (by simp) R ht (by simpa using size)
  intro V _ R ht size
  exact BilateralFork.four_saved _ _ (by omega : 3≤4+r) (by exact @left) (regular_path root word r)
    F x w nx src (by exact @whole) (by exact @cut) fullRoom cutRoom hb R ht size

end SumnerLocal.ThreeArmBounds.Pivot.FourVertexPath

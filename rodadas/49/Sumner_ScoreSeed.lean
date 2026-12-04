import Sumner_RepeatLeaf

namespace SumnerLocal.ThreeArmBounds.ScoreSeed
open Finset MixedBrooms SinkExtension Attachment.Graft
open MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed
open scoped BigOperators Classical

variable {M : ℕ} {X : Type} [Fintype X]

/-- A bound on the number of vertices below a prescribed score, checked by
summing the scores on the low set and on its complement. -/
def LowBound (M hi t B : ℕ) : Prop := t=0 ∨ ∀ c : Fin (M+1),
  M*(M-1) ≤ 2*(c.val*(t-1)+(M-c.val)*hi) → c.val≤B
instance (M hi t B : ℕ) : Decidable (LowBound M hi t B) := by unfold LowBound; infer_instance

noncomputable def low (R : Fin M → Fin M → Prop) (t : ℕ) :=
  (univ : Finset (Fin M)).filter fun x => (nb R x).card<t

theorem few (R : Fin M → Fin M → Prop) (ht : Tournament R) {hi t B : ℕ}
    (cap : ∀ x, (nb R x).card≤hi) (bound : LowBound M hi t B) : (low R t).card≤B := by
  classical
  rcases bound with rfl|numeric
  · simp [low]
  let A := low R t
  let d := fun x => (nb R x).card
  have left : (∑ x ∈ A,d x)≤A.card*(t-1) := by
    calc
      _ ≤ ∑ _x ∈ A,(t-1) := sum_le_sum (fun x hx => by
        have h := (mem_filter.mp hx).2
        change d x<t at h; omega)
      _ = _ := by simp
  have right : (∑ x ∈ Aᶜ,d x)≤(M-A.card)*hi := by
    calc
      _ ≤ ∑ _x ∈ Aᶜ,hi := sum_le_sum (fun x _ => cap x)
      _ = _ := by simp [card_compl]
  have total := (Pivot.scores_valid R ht).total
  change 2*(∑ x,d x)=M*(M-1) at total
  have combined := Nat.add_le_add left right
  rw [sum_add_sum_compl] at combined
  have count : A.card≤M := (card_le_univ A).trans_eq (Fintype.card_fin _)
  exact numeric ⟨A.card,by omega⟩ (by dsimp; omega)

theorem by_scores {D : X → X → Prop} {K : Type} (P : K → Pivot.Rule D) (M lo hi : ℕ)
    (cover : ∀ z : Fin M, (lo≤z.val ∧ z.val≤hi) ∨ ∃ k,
      (P k).outgoing≤z.val ∧ z.val+(P k).incoming<M)
    (middle : ∀ (R : Fin M → Fin M → Prop), Tournament R →
      (∀ v,lo≤(nb R v).card ∧ (nb R v).card≤hi) → Embeds D R) : Universal D M := by
  apply Pivot.of_exact
  intro R ht
  by_cases ok : ∀ v,lo≤(nb R v).card ∧ (nb R v).card≤hi
  · exact middle R ht ok
  classical
  push_neg at ok
  obtain ⟨v,h⟩ := ok
  have total := RootDegrees.degree_total R ht v
  rw [Fintype.card_fin] at total
  rcases cover ⟨(nb R v).card,by omega⟩ with h'|⟨k,one,two⟩
  · exact False.elim (by dsimp at h'; omega)
  · exact (P k).realize R ht v (by dsimp at two; omega) one

def Placed {X V : Type} [Fintype V] (D : X → X → Prop) (R : V → V → Prop)
    (g : X → ℕ) (S : Finset X) : Prop :=
  ∃ f : X → V, Set.InjOn f (↑S) ∧ (∀ u∈S,∀ v∈S,D u v → R (f u) (f v)) ∧
    ∀ i∈S,g i≤(nb R (f i)).card

theorem start {n k : ℕ} (D : Fin n → Fin n → Prop) (E : Fin k → Fin k → Prop)
    (g : Fin n → ℕ) (C : Finset (Fin n)) (index : Fin n → Fin k) (budget t hi : ℕ)
    (good : Universal E budget) (ij : ∀ u∈C,∀ v∈C,index u=index v → u=v)
    (arcs : ∀ u∈C,∀ v∈C,D u v → E (index u) (index v)) (grade : ∀ i∈C,g i≤t)
    (R : Fin M → Fin M → Prop) (ht : Tournament R) (cap : ∀ x,(nb R x).card≤hi)
    (bound : LowBound M hi t (M-budget)) (fits : budget≤M) : Placed D R g C := by
  classical
  let A := (low R t)ᶜ
  have many := few R ht cap bound
  have size : budget≤Fintype.card (↑A : Type) := by
    rw [Fintype.card_coe,card_compl,Fintype.card_fin]; omega
  obtain ⟨f,fa⟩ := good _ (tournament_pull ht (Subtype.val_injective : Function.Injective (Subtype.val : (↑A : Type) → Fin M))) size
  refine ⟨fun i => (f (index i)).val,fun i hi j hj eq => ij i hi j hj
    (f.injective (Subtype.ext eq)),fun u hu v hv h => fa _ _ (arcs u hu v hv h),?_⟩
  intro i ci
  have m := (f (index i)).property
  have notLow : ¬(nb R (f (index i)).val).card<t := fun h =>
    (mem_compl.mp m) (mem_filter.mpr ⟨mem_univ _,h⟩)
  exact (grade i ci).trans (Nat.le_of_not_lt notLow)

noncomputable def usedLabels {X : Type} [DecidableEq X] (D : X → X → Prop) [DecidableRel D]
    (S : Finset X) (p : X) (b : Bool) := S.filter fun i => i≠p ∧ ¬(if b then D i p else D p i)

theorem advance {n} (D : Fin n → Fin n → Prop) [DecidableRel D] (g : Fin n → ℕ)
    (S : Finset (Fin n)) (x p : Fin n) (b : Bool) (lo hi B : ℕ)
    (hp : p∈S) (hx : x∉S) (self : ¬D x x)
    (attachments : ∀ i∈S,(D i x → i=p ∧ b=true) ∧ (D x i → i=p ∧ b=false))
    (room : (usedLabels D S p b).card + B < (if b then max lo (g p) else M-1-hi))
    (count : LowBound M hi (g x) B) (R : Fin M → Fin M → Prop) (ht : Tournament R)
    (scores : ∀ v,lo≤(nb R v).card ∧ (nb R v).card≤hi) (old : Placed D R g S) :
    Placed D R g (insert x S) := by
  classical
  obtain ⟨f,inj,edges,qual⟩ := old
  let A := nb (orient R b) (f p)
  let bad := (usedLabels D S p b).image f ∪ low R (g x)
  have size : bad.card ≤ (usedLabels D S p b).card + B :=
    card_union_le _ _ |>.trans (Nat.add_le_add card_image_le (few R ht (fun v => (scores v).2) count))
  have avail : (if b then max lo (g p) else M-1-hi)≤A.card := by
    have h := scores (f p)
    have total := RootDegrees.degree_total R ht (f p)
    rw [Fintype.card_fin] at total
    cases b
    · change M-1-hi ≤ (nb (rev R) (f p)).card; omega
    · exact max_le h.1 (qual p hp)
  have existsFree : ∃ y∈A,y∉bad := by
    by_contra! h
    exact (Nat.not_le_of_lt (size.trans_lt (room.trans_le avail))) (card_le_card h)
  obtain ⟨y,ya,yb⟩ := existsFree
  have arc := (mem_nb (orient R b) (f p) y).mp ya
  have fresh (i) (si : i∈S) : y≠f i := by
    rintro rfl
    have pi : i≠p := by rintro rfl; exact ((orient_law ht b _ _).mp arc).1 rfl
    have forward : ¬(if b then D i p else D p i) := by
      cases b
      · intro h; exact ((ht _ _).mp arc).2 (edges p hp i si h)
      · intro h; exact ((ht _ _).mp arc).2 (edges i si p hp h)
    exact yb (mem_union_left _ (mem_image_of_mem _ (mem_filter.mpr ⟨si,pi,forward⟩)))
  let f' := fun i => if i=x then y else f i
  have same (i) (hi : i∈S) : f' i=f i := if_neg (show i≠x from fun eq => hx (eq ▸ hi))
  have atx : f' x=y := if_pos rfl
  refine ⟨f',?_,?_,?_⟩
  · intro i hi j hj eq
    rcases mem_insert.mp hi with rfl|si <;> rcases mem_insert.mp hj with rfl|sj
    · rfl
    · exact False.elim (fresh _ sj (atx.symm.trans (eq.trans (same _ sj))))
    · exact False.elim (fresh _ si (atx.symm.trans (eq.symm.trans (same _ si))))
    · exact inj si sj ((same _ si).symm.trans (eq.trans (same _ sj)))
  · intro i hi j hj h
    rcases mem_insert.mp hi with rfl|si <;> rcases mem_insert.mp hj with rfl|sj
    · exact False.elim (self h)
    · obtain ⟨rfl,hb⟩ := (attachments _ sj).2 h
      rw [atx,same _ sj]; cases hb; exact arc
    · obtain ⟨rfl,hb⟩ := (attachments _ si).1 h
      rw [atx,same _ si]; cases hb; exact arc
    · rw [same _ si,same _ sj]; exact edges _ si _ sj h
  · intro i hi
    rcases mem_insert.mp hi with rfl|si
    · rw [atx]; exact Nat.le_of_not_lt (fun h => yb (mem_union_right _
        (mem_filter.mpr ⟨mem_univ _,h⟩)))
    · rw [same _ si]; exact qual i si

theorem finish {V : Type} [Fintype V] {D : X → X → Prop} {R : V → V → Prop} {g : X → ℕ}
    {S : Finset X} (allIn : ∀ i,i∈S) (h : Placed D R g S) : Embeds D R := by
  obtain ⟨f,ij,fa,_⟩ := h
  exact ⟨⟨f,fun i j => ij (allIn i) (allIn j)⟩,fun i j => fa i (allIn i) j (allIn j)⟩

/-- A step is (new label, parent, direction from parent, bound on low-score vertices). -/
abbrev Step (n : ℕ) := Fin n × Fin n × Bool × ℕ

noncomputable def check {n : ℕ} (D : Fin n → Fin n → Prop) [DecidableRel D]
    (g : Fin n → ℕ) (M lo hi : ℕ) (S : Finset (Fin n)) : List (Step n) → Bool
  | [] => decide (∀ i,i∈S)
  | (x,p,b,B)::tail =>
    decide (p∈S ∧ x∉S ∧ ¬D x x ∧
      (∀ i∈S,(D i x → i=p ∧ b=true) ∧ (D x i → i=p ∧ b=false)) ∧
      (usedLabels D S p b).card+B<(if b then max lo (g p) else M-1-hi) ∧ LowBound M hi (g x) B) &&
    check D g M lo hi (insert x S) tail

theorem run {n : ℕ} (D : Fin n → Fin n → Prop) [DecidableRel D]
    (g : Fin n → ℕ) (M lo hi : ℕ) (S : Finset (Fin n)) (steps : List (Step n))
    (ok : check D g M lo hi S steps=true) (R : Fin M → Fin M → Prop) (ht : Tournament R)
    (scores : ∀ v,lo≤(nb R v).card ∧ (nb R v).card≤hi) (old : Placed D R g S) : Embeds D R := by
  induction steps generalizing S with
  | nil => exact finish (of_decide_eq_true ok) old
  | cons head tail ih =>
    rcases head with ⟨x,p,b,B⟩
    simp only [check,Bool.and_eq_true,decide_eq_true_eq] at ok
    obtain ⟨⟨hp,hx,self,att,room,count⟩,two⟩ := ok
    exact ih _ two (advance D g S x p b lo hi B hp hx self att room count R ht scores old)

end SumnerLocal.ThreeArmBounds.ScoreSeed

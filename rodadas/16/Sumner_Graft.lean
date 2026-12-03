import Sumner_PathFan
import Sumner_EightIn
import Sumner_NineOut

/-! Attach a starred hub and a directed path to a rooted pattern. The star
and path are reserved first. The rooted copy lives in their complement. -/
namespace SumnerLocal.MixedBrooms.Attachment.Graft
open Finset
variable {V : Type} [Fintype V]

abbrev Pattern := (U : Type) → [Fintype U] → (U → U → Prop) → U → Prop

def Guaranteed (F : Pattern) (m N : ℕ) : Prop :=
  ∀ (U : Type) [Fintype U] (R : U → U → Prop), Tournament R →
    ∀ M : Finset U, m ≤ M.card → N ≤ Fintype.card U → ∃ g ∈ M, F U R g

def orient (R : V → V → Prop) (forward : Bool) (x y : V) : Prop :=
  if forward then R x y else R y x

theorem orient_law {R : V → V → Prop} (ht : Tournament R) (d : Bool) :
    Tournament (orient R d) := by
  cases d with
  | true => exact ht
  | false => intro x y; simpa only [ne_comm] using ht y x

/-- H is the host relation in the direction chosen for the hub edge. The
a and b leaves are respectively incoming and outgoing in H. T orients the
long path and the final edge into the marked root. Lists start at its tip. -/
def Joined (R H T : V → V → Prop) (F : Pattern) (a b k : ℕ) : Prop :=
  ∃ (h v : V) (L : List V) (I O D : Finset V),
    I.card = a ∧ O.card = b ∧ Disjoint I O ∧ h ∉ I ∧ h ∉ O ∧
    (∀ x ∈ I, H x h) ∧ (∀ x ∈ O, H h x) ∧
    L.length = k ∧ (v::L).Nodup ∧ List.Chain (fun x y => T y x) v L ∧
    (∀ x ∈ v::L, x ≠ h ∧ x ∉ I ∧ x ∉ O ∧ H h x) ∧
    (∀ x ∈ D, x ≠ h ∧ x ∉ I ∧ x ∉ O ∧ x ∉ v::L) ∧
    ∃ g : {x // x ∈ D}, T v g.val ∧ F {x // x ∈ D} (fun x y => R x.val y.val) g

/-- Any rooted guarantee can be used after reserving the hub and path. -/
theorem graft (R H T : V → V → Prop) (hr : Tournament R) (hh : Tournament H)
    (ht : Tournament T) (F : Pattern) (a b k m N : ℕ) (pos : 0 < m)
    (guarantee : Guaranteed F m N)
    (space : a+b+k+2+N ≤ Fintype.card V)
    (degree : (2*a-1)+(2*(b+k+2*m)-1) < Fintype.card V) : Joined R H T F a b k := by
  classical
  obtain ⟨h,hi,ho⟩ := score H hh a (b+k+2*m) degree
  obtain ⟨I,hI,ci⟩ := le_card_iff_exists_subset_card.mp hi
  obtain ⟨A,hA,ca⟩ := le_card_iff_exists_subset_card.mp ho
  obtain ⟨O,hO,co⟩ := le_card_iff_exists_subset_card.mp (show b ≤ A.card by omega)
  have inc {x} (hx : x ∈ I) : H x h := (mem_filter.mp (hI hx)).2
  have out {x} (hx : x ∈ A) : H h x := (mem_filter.mp (hA hx)).2
  have sep {x} (hx : x ∈ A) : x ∉ I := fun xi => ((hh _ _).mp (out hx)).2 (inc xi)
  let B := A \ O
  have free {x} (hx : x ∈ B) : x ≠ h ∧ x ∉ I ∧ x ∉ O ∧ H h x := by
    obtain ⟨xa,xo⟩ := mem_sdiff.mp hx
    exact ⟨((hh _ _).mp (out xa)).1.symm,sep xa,xo,out xa⟩
  have sizeB : k+2*m ≤ B.card := by change k+2*m ≤ (A \ O).card; rw [card_sdiff hO,ca,co]; omega
  obtain ⟨v,L,P,len,nd,chain,pathIn,cp,marks⟩ := PathFan.path_fan T ht B k m pos sizeB
  let E := insert h ((I ∪ O) ∪ (v::L).toFinset)
  let D := Eᶜ
  have allowed (x : V) : x ∈ D ↔ x ≠ h ∧ x ∉ I ∧ x ∉ O ∧ x ∉ v::L := by
    simp only [D,E,mem_compl,mem_insert,mem_union,List.mem_toFinset,not_or]
    tauto
  have room : N ≤ Fintype.card {x // x ∈ D} := by
    rw [Fintype.card_coe,show D = Eᶜ from rfl,card_compl]
    have h1 := card_union_le I O
    have h2 := card_union_le (I ∪ O) (v::L).toFinset
    have h3 := card_insert_le h ((I ∪ O) ∪ (v::L).toFinset)
    rw [List.toFinset_card_of_nodup nd,List.length_cons,len] at h2
    dsimp [E]; omega
  have lift (x : {x // x ∈ P}) : x.val ∈ D := by
    obtain ⟨xb,xl,_⟩ := marks x x.property
    obtain ⟨xh,xi,xo,_⟩ := free xb
    exact (allowed _).mpr ⟨xh,xi,xo,xl⟩
  let incl : {x // x ∈ P} ↪ {x // x ∈ D} :=
    ⟨fun x => ⟨x.val,lift x⟩,fun _ _ eq => Subtype.ext (congrArg (fun q : {x // x ∈ D} => q.val) eq)⟩
  let M := univ.map incl
  have cm : m ≤ M.card := by simp [M,cp]
  let rel (x y : {x // x ∈ D}) := R x.val y.val
  have law : Tournament rel := by
    intro x y; change R x.val y.val ↔ x ≠ y ∧ ¬ R y.val x.val
    rw [hr]; exact and_congr_left (fun _ => not_congr Subtype.ext_iff.symm)
  obtain ⟨g,hg,copy⟩ := guarantee _ rel law M cm room
  obtain ⟨z,_,eq⟩ := mem_map.mp hg
  have vg : T v g.val := by rw [← eq]; exact (marks z z.property).2.2
  have loop : ¬ H h h := fun e => ((hh _ _).mp e).1 rfl
  exact ⟨h,v,L,I,O,D,ci,co,disjoint_left.mpr (fun _ xi xo => sep (hO xo) xi),
    fun e => loop (inc e),fun e => loop (out (hO e)),fun _ e => inc e,fun _ e => out (hO e),
    len,nd,chain,fun x e => free (pathIn x e),fun x e => (allowed x).mp e,g,vg,copy⟩

def Fork (d : Bool) : Pattern := fun _ _ R g =>
  At R 2 1 (if d then 0 else 1) (if d then 1 else 0) g

/-- The two arc-direction switches are independent. Relative to the original
R, the leaves at h exchange orientations when hubForward is false. -/
abbrev Family (R : V → V → Prop) (hubForward pathForward d : Bool) (a b k : ℕ) :=
  Joined R (orient R hubForward) (orient R pathForward) (Fork d) a b k

theorem fork_guarantee (d : Bool) : Guaranteed (Fork d) (if d then 3 else 4) (if d then 9 else 8) := by
  cases d with
  | false => exact fun _ _ R ht M hm hv => Cover.EightIn.upper R ht M hm hv
  | true => exact fun _ _ R ht M hm hv => Cover.NineOut.upper R ht M hm hv

theorem family_bound (R : V → V → Prop) (ht : Tournament R) (hubForward pathForward d : Bool)
    (a b k : ℕ) (space : a+b+k+2+(if d then 9 else 8) ≤ Fintype.card V)
    (degree : (2*a-1)+(2*(b+k+2*(if d then 3 else 4))-1) < Fintype.card V) :
    Family R hubForward pathForward d a b k :=
  graft R _ _ ht (orient_law ht _) (orient_law ht _) _ _ _ _ _ _ (by cases d <;> decide)
    (fork_guarantee d) space degree

/-- The two blocks and the bridge contain n=a+b+k+9 vertices. -/
theorem sumner_family (R : V → V → Prop) (ht : Tournament R) (hubForward pathForward d : Bool)
    (a b k : ℕ) (size : 2*(a+b+k+9)-2 ≤ Fintype.card V) :
    Family R hubForward pathForward d a b k := by
  apply family_bound R ht
  all_goals cases d <;> simp <;> omega

theorem outward_saving (R : V → V → Prop) (ht : Tournament R) (hubForward pathForward : Bool)
    (a b k : ℕ) (size : 2*(a+b+k+9)-6 ≤ Fintype.card V) :
    Family R hubForward pathForward true a b k := by
  apply family_bound R ht <;> simp <;> omega

/-- Numerical improvements when the hub needs at least one neighbour
on the side opposite to the path pool. -/
theorem opposite_leaf_saving (R : V → V → Prop) (ht : Tournament R) (hubForward pathForward d : Bool)
    (a b k : ℕ) (ha : 0 < a)
    (size : 2*(a+b+k+9)-(if d then 7 else 3) ≤ Fintype.card V) :
    Family R hubForward pathForward d a b k := by
  apply family_bound R ht
  all_goals cases d <;> simp_all <;> omega

end SumnerLocal.MixedBrooms.Attachment.Graft

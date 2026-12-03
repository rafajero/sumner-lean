import Sumner_LabelledGraft

/-! A pair of oppositely oriented edges resets a rooted pattern to two marks. -/
namespace SumnerLocal.MixedBrooms.Attachment.Turn
open Finset Graft
variable {V : Type} [Fintype V]

/-- All k other incoming neighbours of v avoid w and v. -/
def Connector (T : V → V → Prop) (M : Finset V) (k : ℕ) : Prop :=
  ∃ w ∈ M, ∃ v, T w v ∧ ∃ P : Finset V, P.card = k ∧
    ∀ x ∈ P, x ≠ w ∧ x ≠ v ∧ T x v

theorem two_marks (T : V → V → Prop) (ht : Tournament T) (M : Finset V) (k : ℕ)
    (hm : 2 ≤ M.card) (size : 3*k+1 ≤ Fintype.card V) : Connector T M k := by
  classical
  obtain ⟨w,wm,v,vm,wv⟩ : ∃ w ∈ M, ∃ v ∈ M, T w v := by
    obtain ⟨w,hw,v,hv,ne⟩ := Finset.one_lt_card.mp (show 1 < M.card by omega)
    by_cases e : T w v
    · exact ⟨w,hw,v,hv,e⟩
    · exact ⟨v,hv,w,hw,(ht _ _).mpr ⟨ne.symm,e⟩⟩
  let I := univ.filter (fun x => T x v)
  by_cases hi : k+1 ≤ I.card
  · have win : w ∈ I := mem_filter.mpr ⟨mem_univ _,wv⟩
    have room : k ≤ (I.erase w).card := by rw [card_erase_of_mem win]; omega
    obtain ⟨P,sub,cp⟩ := le_card_iff_exists_subset_card.mp room
    refine ⟨w,wm,v,wv,P,cp,?_⟩
    intro x hx
    obtain ⟨neq,xi⟩ := mem_erase.mp (sub hx)
    have xv : T x v := (mem_filter.mp xi).2
    exact ⟨neq,((ht _ _).mp xv).1,xv⟩
  · let S := univ.filter (T v)
    have partition : Iᶜ = insert v S := by
      ext x
      simp only [I,S,mem_compl,mem_insert,mem_filter,mem_univ,true_and]
      by_cases eq : x = v
      · subst x; simpa only [true_or,iff_true] using (fun e : T v v => ((ht _ _).mp e).1 rfl)
      · simp [eq,ht v x,Ne.symm eq]
    have count := congrArg Finset.card partition
    rw [card_compl,card_insert_of_not_mem (show v ∉ S by
      intro h; exact ((ht _ _).mp (mem_filter.mp h).2).1 rfl)] at count
    have room : (2*k-1)+(2*0-1) < S.card := by
      by_cases z : k=0
      · subst k
        have : w ∈ I := mem_filter.mpr ⟨mem_univ _,wv⟩
        have := card_pos.mpr ⟨w,this⟩
        omega
      · omega
    obtain ⟨z,zS,many,_⟩ := degrees_on T ht S k 0 room
    obtain ⟨P,sub,cp⟩ := le_card_iff_exists_subset_card.mp many
    refine ⟨v,vm,z,(mem_filter.mp zS).2,P,cp,?_⟩
    intro x hx
    obtain ⟨xs,xz⟩ := mem_filter.mp (sub hx)
    exact ⟨((ht _ _).mp (mem_filter.mp xs).2).1.symm,((ht _ _).mp xz).1,xz⟩

/-- w and g both point to v in the chosen direction. All downstream vertices
are drawn from the complement of {w,v}. -/
def Pair (d : Bool) (F : Pattern) : Pattern := fun U _ R w =>
  ∃ (v : U) (D : Finset U), orient R d w v ∧
    (∀ x ∈ D, x ≠ w ∧ x ≠ v) ∧ ∃ g : {x // x ∈ D},
      orient R d g.val v ∧ F {x // x ∈ D} (fun x y => R x.val y.val) g

theorem reset {F : Pattern} {m N : ℕ} (old : Guaranteed F m N) (d : Bool) :
    Guaranteed (Pair d F) 2 (max (N+2) (3*m+1)) := by
  classical
  intro U _ R ht M hm room
  obtain ⟨w,wm,v,wv,P,cp,marks⟩ := two_marks (orient R d) (orient_law ht d) M m hm (by omega)
  let D : Finset U := ({w,v} : Finset U)ᶜ
  have allow (x : U) : x ∈ D ↔ x ≠ w ∧ x ≠ v := by simp [D,not_or]
  let incl : {x // x ∈ P} ↪ {x // x ∈ D} :=
    ⟨fun x => ⟨x.val,(allow _).mpr ⟨(marks x x.property).1,(marks x x.property).2.1⟩⟩,
      fun _ _ e => Subtype.ext (congrArg (fun z : {x // x ∈ D} => z.val) e)⟩
  let Q := univ.map incl
  have enough : m ≤ Q.card := by simp [Q,cp]
  have size : N ≤ Fintype.card {x // x ∈ D} := by
    rw [Fintype.card_coe,show D = _ from rfl,card_compl,card_pair (((orient_law ht d) _ _).mp wv).1]
    omega
  let rel (x y : {x // x ∈ D}) := R x.val y.val
  have law : Tournament rel := by
    intro x y; change R x.val y.val ↔ x ≠ y ∧ ¬ R y.val x.val
    rw [ht]; exact and_congr_left (fun _ => not_congr Subtype.ext_iff.symm)
  obtain ⟨g,hg,copy⟩ := old _ rel law Q enough size
  obtain ⟨u,_,eq⟩ := mem_map.mp hg
  refine ⟨w,wm,v,D,wv,fun x hx => (allow x).mp hx,g,?_,copy⟩
  rw [← eq]; exact (marks u u.property).2.2

/-- The list is read from the outermost pair towards the rooted pattern. -/
def Turns (ds : List Bool) (F : Pattern) : Pattern :=
  List.rec F (fun d _ rest => Pair d rest) ds

theorem iterate {F : Pattern} {N : ℕ} (old : Guaranteed F 2 N) (large : 5 ≤ N)
    (ds : List Bool) : Guaranteed (Turns ds F) 2 (N+2*ds.length) := by
  induction ds with
  | nil => simpa [Turns] using old
  | cons d ds ih =>
    have h := reset ih d
    change Guaranteed (Pair d (Turns ds F)) 2 (N+2*(ds.length+1))
    convert h using 1; omega

theorem fork_pairs (ds : List Bool) (d sign : Bool) :
    Guaranteed (Turns ds (Pair sign (Fork d))) 2 ((if d then 11 else 13)+2*ds.length) := by
  cases d <;> apply iterate (reset (fork_guarantee _) sign) (by decide)

end SumnerLocal.MixedBrooms.Attachment.Turn

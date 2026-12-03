import Sumner_Turn
import Sumner_FanSharp

namespace SumnerLocal.MixedBrooms.Attachment.Turn
open Finset
namespace Sharp

abbrev Host (s : ℕ) (S : Type) := Fin (s+1) ⊕ (Unit ⊕ S)
private noncomputable abbrev left {s S} (i : Fin (s+1)) : Host s S := .inl i
private noncomputable abbrev mid {s S} : Host s S := .inr (.inl ())
private noncomputable abbrev right {s S} (z : S) : Host s S := .inr (.inr z)

/-- Left beats the singleton, which beats the right, which beats the left.
The right uses the reverse of the obstructing fan tournament. -/
private def cycle {S : Type} (s : ℕ) (R : S → S → Prop) (x y : Host s S) : Prop :=
  Sum.elim (fun a => Sum.elim (fun b => a < b) (Sum.elim (fun _ => True) (fun _ => False)) y)
    (Sum.elim (fun _ => Sum.elim (fun _ => False) (Sum.elim (fun _ => False) (fun _ => True)) y)
      (fun z => Sum.elim (fun _ => True) (Sum.elim (fun _ => False) (fun u => R u z)) y)) x

private theorem law {S : Type} (s : ℕ) {R : S → S → Prop} (ht : Tournament R) :
    Tournament (cycle s R) := by
  intro x y
  rcases x with a | ⟨⟨⟩⟩ | z <;> rcases y with b | ⟨⟨⟩⟩ | u <;> simp [cycle]
  · change a.val < b.val ↔ ¬ a = b ∧ a.val ≤ b.val
    rw [Fin.ext_iff]; omega
  · simpa only [ne_comm] using ht u z

private theorem blocked {S : Type} [Fintype S] [DecidableEq S] (s : ℕ) {R : S → S → Prop}
    (ht : Tournament R) (bad : ¬ PathFan.Fan R univ 0 (s+1)) :
    ¬ Connector (cycle s R) {left (S := S) (Fin.last s),(mid : Host s S)} (s+1) := by
  classical
  rintro ⟨w,wm,v,wv,P,cp,marks⟩
  rcases mem_insert.mp wm with eq | single
  · subst w
    rcases v with a | ⟨⟨⟩⟩ | z
    · change (Fin.last s).val < a.val at wv; have := a.isLt; simp at wv; omega
    · let incl : Fin (s+1) ↪ Host s S := ⟨Sum.inl,Sum.inl_injective⟩
      have hα : left (Fin.last s) ∈ univ.map incl := mem_map.mpr ⟨_,mem_univ _,rfl⟩
      have sub : P ⊆ (univ.map incl).erase (left (Fin.last s)) := by
        intro x hx; obtain ⟨nw,_,edge⟩ := marks x hx
        apply mem_erase.mpr; refine ⟨nw,?_⟩
        rcases x with i | ⟨⟨⟩⟩ | z
        · exact mem_map.mpr ⟨i,mem_univ _,rfl⟩
        · exact False.elim edge
        · exact False.elim edge
      have h := card_le_card sub
      rw [card_erase_of_mem hα,card_map,card_univ,Fintype.card_fin,cp] at h; omega
    · exact False.elim wv
  · have eq := mem_singleton.mp single; subst w
    rcases v with i | ⟨⟨⟩⟩ | z
    · exact False.elim wv
    · exact False.elim wv
    · have lift (x : {x // x ∈ P}) : ∃ u : S, x.val = right u ∧ R z u := by
        obtain ⟨nw,_,edge⟩ := marks x x.property
        rcases e : x.val with i | ⟨⟨⟩⟩ | u
        · rw [e] at edge; exact False.elim edge
        · exact False.elim (nw e)
        · rw [e] at edge; exact ⟨u,rfl,edge⟩
      choose f repr arc using lift
      let emb : {x // x ∈ P} ↪ S := ⟨f,by
        intro x y eq; exact Subtype.ext ((repr x).trans ((congrArg right eq).trans (repr y).symm))⟩
      apply bad
      refine ⟨z,[],univ.map emb,rfl,by simp,List.Chain.nil,by simp,by simp [cp],?_⟩
      intro x hx; obtain ⟨u,_,rfl⟩ := mem_map.mp hx
      exact ⟨mem_univ _,by simpa using ((ht _ _).mp (arc u)).1.symm,arc u⟩

end Sharp

def ForcesConnector (k n : ℕ) : Prop :=
  ∀ (V : Type) [Fintype V] (T : V → V → Prop), Tournament T →
    ∀ M : Finset V, 2 ≤ M.card → n ≤ Fintype.card V → Connector T M k

/-- Sharp for the auxiliary two-mark connector, independently of any fork. -/
theorem exact_connector_order (k n : ℕ) (pos : 0 < k) : ForcesConnector k n ↔ 3*k+1 ≤ n := by
  classical
  constructor
  · intro good; by_contra! small
    cases k with
    | zero => omega
    | succ s =>
      obtain ⟨R,ht,bad⟩ := PathFan.fan_obstruction 0 s
      apply Sharp.blocked s ht bad
      apply good _ _ (Sharp.law s ht)
      · classical simp [Sharp.left,Sharp.mid]
      · simp [Sharp.Host,PathFan.Blocks]; omega
  · intro bound V _ T ht M hm hn; exact two_marks T ht M k hm (by omega)

end SumnerLocal.MixedBrooms.Attachment.Turn

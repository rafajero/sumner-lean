import Sumner_MixedSharp
import Sumner_ReversedSharp

namespace SumnerLocal.MixedBrooms.MixedCentre.Sharp
open Finset
variable {V : Type} [Fintype V]

theorem no_inward_iff (R : V → V → Prop) (ht : Tournament R) (k : ℕ) (D : V → Prop) (g : V) :
    At R 0 k D g ↔ ReversedSpine.At R k D g := by
  classical
  constructor
  · rintro ⟨p,c,I,O,dp,dc,dg,cg,pc,pg,_,co,_,out⟩
    have pcn := ((ht p c).mp pc).1
    have pgn := ((ht p g).mp pg).1
    refine ⟨dg,p,c,dp,dc,by simp [List.nodup_cons, *],pc,pg,O,co,?_⟩
    intro z hz
    obtain ⟨dz,zg,cz⟩ := out z hz
    exact ⟨dz,fun e => ((ht p c).mp pc).2 (e ▸ cz),((ht c z).mp cz).1.symm,zg,cz⟩
  · rintro ⟨dg,p,c,dp,dc,nd,pc,pg,O,cl,ho⟩
    have cg : c ≠ g := by simp [List.nodup_cons] at nd; exact nd.2
    exact ⟨p,c,∅,O,dp,dc,dg,cg,pc,pg,rfl,cl,by simp,
      fun z e => ⟨(ho z e).1,(ho z e).2.2.2⟩⟩

theorem outward_only (k N : ℕ) (pos : 0 < k) : PairGuarantee 0 k N ↔ 2*k+3 ≤ N := by
  constructor
  · intro claim
    by_contra h
    obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt pos)
    let U := ReversedSpine.Sharp.Host m
    let R := ReversedSpine.Sharp.joined m
    have ht := ReversedSpine.Sharp.joined_tournament m
    have size : N ≤ Fintype.card U := by
      change N ≤ Fintype.card (ReversedSpine.Sharp.Host m)
      rw [ReversedSpine.Sharp.host_order]; omega
    have fail (g : Fin 3) : ¬ At R 0 (m+1) (fun _ => True) (.inl g) := fun e =>
      ReversedSpine.Sharp.upper_triangle_fails m g ((no_inward_iff R ht _ _ _).mp e)
    have ne : (Sum.inl 0 : U) ≠ .inl 1 := fun e => (show (0 : Fin 3) ≠ 1 by decide) (Sum.inl.inj e)
    exact (claim U R ht size _ _ ne).elim (fail 0) (fail 1)
  · intro bound U _ R ht size a b ne
    exact (ReversedSpine.all_but_one R ht k pos (le_trans bound size) a b ne).imp
      (no_inward_iff R ht _ _ _).mpr (no_inward_iff R ht _ _ _).mpr

/-- Classification for every orientation of a nonempty set of private leaves. -/
theorem all_orientations (i k N : ℕ) (leaves : 0 < i+k) :
    PairGuarantee i k N ↔ 2*(i+k)+2+(if i=0 ∨ k=0 then 1 else 0) ≤ N := by
  by_cases hi : i=0
  · subst i; simpa using outward_only k N (by omega)
  rw [exact_threshold i k N (by omega)]
  by_cases hk : k=0
  · simp [hi,hk]
  · simp [hi,hk]; omega

end SumnerLocal.MixedBrooms.MixedCentre.Sharp

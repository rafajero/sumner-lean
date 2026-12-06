import Sumner_Endpoint100
namespace SumnerLocal.Round101
open Finset
/-- All alternatives use one common core. The moved endpoint has enough
space to supply the union Hall bound at each legal alternative. -/
theorem many_choices {V : Type*} [DecidableEq V] (F N G : Finset V)
    (v : V) (A : V → Finset V) (k : Nat) (outside : v ∉ F) (legal : G ⊆ F)
    (quota : k ≤ (F ∩ N).card) (many : k < G.card)
    (slack : ∀ g ∈ G, 2*k ≤ (A g).card) :
    ∃ g ∈ G, let B := insert v (F.erase g) ∩ N
             k ≤ (A g).card ∧ k ≤ B.card ∧ 2*k ≤ (A g ∪ B).card := by
  classical
  by_contra h
  have bad (g : V) (hg : g ∈ G) : (F ∩ N).card = k ∧ g ∈ N ∧ v ∉ N := by
    have mem := legal hg
    have orig : insert g (F.erase g) = F := insert_erase mem
    have hv : v ∉ F.erase g := fun hv => outside (mem_of_mem_erase hv)
    have iff := Round100.endpoint_pools (A g) (F.erase g) N g v k
      (not_mem_erase _ _) hv (slack g hg) (by rwa [orig])
    rw [orig] at iff
    by_contra no
    exact h ⟨g,hg,iff.mpr no⟩
  obtain ⟨g,hg⟩ := card_pos.mp (Nat.zero_lt_of_lt many)
  have sub : G ⊆ F ∩ N := fun x hx => mem_inter.mpr ⟨legal hx,(bad x hx).2.1⟩
  have bound := card_le_card sub
  rw [(bad g hg).1] at bound
  omega
set_option linter.hashCommand false
#print axioms many_choices
end SumnerLocal.Round101

import Sumner_Attachment

/-! A directed path with m private outgoing choices at its last vertex.
Lists run backwards from the tip. Inserting a predecessor keeps the tip fixed. -/
namespace SumnerLocal.MixedBrooms.Attachment.PathFan
open Finset
variable {V : Type} [Fintype V]

def Fan (R : V → V → Prop) (B : Finset V) (k m : ℕ) : Prop :=
  ∃ (v : V) (L : List V) (P : Finset V), L.length = k ∧ (v::L).Nodup ∧
    List.Chain (fun x y => R y x) v L ∧ (∀ x ∈ v::L, x ∈ B) ∧ P.card = m ∧
    ∀ x ∈ P, x ∈ B ∧ x ∉ v::L ∧ R v x

private theorem insert_pred {R : V → V → Prop} (ht : Tournament R) (x : V) (L : List V) (v : V)
    (chain : List.Chain (fun a b => R b a) v L) (fresh : x ∉ L) (xv : R x v) :
    ∃ K : List V, K.Perm (x::L) ∧ List.Chain (fun a b => R b a) v K := by
  induction L generalizing v with
  | nil => exact ⟨[x],List.Perm.refl _,List.Chain.cons xv (List.Chain.nil)⟩
  | cons w L ih =>
    obtain ⟨wv,rest⟩ := List.chain_cons.mp chain
    by_cases wx : R w x
    · exact ⟨x::w::L,List.Perm.refl _,List.Chain.cons xv (List.Chain.cons wx rest)⟩
    · have xw : R x w := (ht _ _).mpr ⟨fun e => fresh (by simp [e]),wx⟩
      obtain ⟨K,perm,formed⟩ := ih w rest (fun h => fresh (List.mem_cons_of_mem _ h)) xw
      exact ⟨w::K,(perm.cons w).trans (List.Perm.swap _ _ _),List.Chain.cons wv formed⟩

private theorem pick (R : V → V → Prop) (ht : Tournament R) (B : Finset V) (m : ℕ)
    (pos : 0 < m) (room : 2*m ≤ B.card) :
    ∃ v ∈ B, ∃ P : Finset V, P.card = m ∧ ∀ z ∈ P, z ∈ B ∧ R v z := by
  classical
  obtain ⟨v,hv,_,many⟩ := degrees_on R ht B 0 m (by omega)
  obtain ⟨P,sub,cp⟩ := le_card_iff_exists_subset_card.mp many
  exact ⟨v,hv,P,cp,fun z hz => mem_filter.mp (sub hz)⟩

/-- k+1 path vertices and m reserved successors of the tip, all inside B. -/
theorem path_fan (R : V → V → Prop) (ht : Tournament R) (B : Finset V)
    (k m : ℕ) (pos : 0 < m) (room : k+2*m ≤ B.card) : Fan R B k m := by
  classical
  induction k with
  | zero =>
    obtain ⟨v,vB,P,cp,hP⟩ := pick R ht B m pos (by omega)
    refine ⟨v,[],P,rfl,by simp,List.Chain.nil,by simpa using vB,cp,?_⟩
    intro z hz; have h := hP z hz
    exact ⟨h.1,by simpa using ((ht _ _).mp h.2).1.symm,h.2⟩
  | succ k ih =>
    obtain ⟨v,L,P,len,nd,chain,inside,cp,marks⟩ := ih (by omega)
    let C := B \ (v::L).toFinset
    have sub : (v::L).toFinset ⊆ B := fun _ h => inside _ (List.mem_toFinset.mp h)
    have sizeC : 2*m ≤ C.card := by
      simp only [C,card_sdiff sub,List.toFinset_card_of_nodup nd,List.length_cons,len]; omega
    have free {x} (h : x ∈ C) : x ∈ B ∧ x ∉ v::L :=
      ⟨(mem_sdiff.mp h).1,fun hx => (mem_sdiff.mp h).2 (List.mem_toFinset.mpr hx)⟩
    by_cases pred : ∃ x ∈ C, R x v
    · obtain ⟨x,hx,xv⟩ := pred
      have fresh := (free hx).2
      obtain ⟨K,perm,hK⟩ := insert_pred ht x L v chain
        (fun h => fresh (List.mem_cons_of_mem _ h)) xv
      have allPerm : (v::K).Perm (x::v::L) := (perm.cons v).trans (List.Perm.swap _ _ _)
      refine ⟨v,K,P,by simpa [len] using perm.length_eq,
        allPerm.nodup_iff.mpr (List.nodup_cons.mpr ⟨fresh,nd⟩),hK,?_,cp,?_⟩
      · intro z hz; rcases List.mem_cons.mp (allPerm.mem_iff.mp hz) with eq | h
        · exact eq ▸ (free hx).1
        · exact inside _ h
      · intro z hz; obtain ⟨zb,zl,vz⟩ := marks _ hz
        refine ⟨zb,fun h => ?_,vz⟩
        rcases List.mem_cons.mp (allPerm.mem_iff.mp h) with e | l
        · exact ((ht _ _).mp vz).2 (e ▸ xv)
        · exact zl l
    · obtain ⟨w,wC,Q,cq,hQ⟩ := pick R ht C m pos sizeC
      have vw : R v w := (ht _ _).mpr ⟨fun e => (free wC).2 (by simp [e]),fun wv => pred ⟨w,wC,wv⟩⟩
      refine ⟨w,v::L,Q,by simp [len],List.nodup_cons.mpr ⟨(free wC).2,nd⟩,
        List.Chain.cons vw chain,?_,cq,?_⟩
      · intro z hz; rcases List.mem_cons.mp hz with e | h
        · exact e ▸ (free wC).1
        · exact inside _ h
      · intro z hz; obtain ⟨zc,wz⟩ := hQ _ hz
        refine ⟨(free zc).1,?_,wz⟩
        simp only [List.mem_cons,not_or] at *
        exact ⟨((ht _ _).mp wz).1.symm,(free zc).2⟩

end SumnerLocal.MixedBrooms.Attachment.PathFan

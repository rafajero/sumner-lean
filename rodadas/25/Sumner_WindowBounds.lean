import Sumner_WindowGrowth

namespace SumnerLocal.MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed.SecondSite.Interior
open Finset Graft Tail

def Upstream {k : ℕ} (W : Window k) : Prop :=
  ∀ a : Fin (k+3) → ℕ, Fits W (· < ·) a → ∀ i, a i ≤ a W.tip

/-- Every skeleton label must be at or before the tip in a transitive host. -/
theorem rank {k : ℕ} (W : Window k) (prior : Upstream W) (r n : ℕ)
    (f : (grow (branch W) r).Nodes ↪ Fin n)
    (arcs : ∀ i j, (grow (branch W) r).arc i j → (f i).val < (f j).val) :
    r+(k+2) ≤ (f (grow (branch W) r).root).val := by
  induction r with
  | zero =>
    let a (i : Fin (k+3)) := (f (.inl i)).val
    have all := prior a (fun i j h => arcs _ _ (Or.inl ⟨i,j,rfl,rfl,h⟩))
    change 0+(k+2) ≤ a W.tip
    by_contra h
    have small (i) : a i < k+2 := by have := all i; omega
    let emb : Fin (k+3) ↪ Fin (k+2) := ⟨fun i => ⟨a i,small i⟩,by
      intro i j eq
      exact Sum.inl.inj (f.injective (Fin.ext (congrArg (fun z : Fin (k+2) => z.val) eq)))⟩
    have card := Fintype.card_le_of_injective _ emb.injective
    simp at card
  | succ r ih =>
    let A := grow (branch W) r
    let old : A.Nodes ↪ Fin n := ⟨fun i => f (.inr i),fun _ _ eq => Sum.inr.inj (f.injective eq)⟩
    have prev := ih old (fun i j h => arcs _ _ (Or.inl ⟨i,j,rfl,rfl,h⟩))
    have step := arcs (.inr A.root) (.inl ()) (Or.inr ⟨rfl,rfl⟩)
    change r+(k+2) ≤ (f (.inr A.root)).val at prev
    change r+1+(k+2) ≤ (f (.inl ())).val; omega

theorem lower {k : ℕ} (W : Window k) (prior : Upstream W) (r : ℕ)
    {m N : ℕ} (good : Guaranteed (Copy (grow (branch W) r)) m N) : r+(k+3) ≤ m := by
  classical
  by_contra hm
  let V := Fin (N+r+k+3)
  let R (a b : V) := a.val < b.val
  have law : Tournament R := by
    intro a b; change a.val < b.val ↔ a ≠ b ∧ ¬ b.val < a.val; rw [← Fin.val_ne_iff]; omega
  let inc : Fin (r+(k+2)) ↪ V := ⟨fun i => ⟨i.val,by omega⟩,fun _ _ e => Fin.ext (congrArg (fun z : V => z.val) e)⟩
  obtain ⟨u,um,f,root,arcs⟩ := good _ R law (univ.map inc) (by simp; omega) (by simp [V]; omega)
  obtain ⟨j,_,eq⟩ := mem_map.mp um
  have late := rank W prior r _ f arcs
  rw [root,← eq] at late
  exact (Nat.not_le_of_lt j.isLt) late

theorem exact_marks {k : ℕ} (W : Window k) (sc : Scaffold W) (hi : HighCase W) (pr : Upstream W)
    (r m N : ℕ) (room : 2*r+2*k+8 ≤ N) :
    Guaranteed (Copy (grow (branch W) r)) m N ↔ r+(k+3) ≤ m := by
  refine ⟨lower W pr r,?_⟩
  intro count V _ R ht M hm hn
  exact upper W sc hi r V R ht M (count.trans hm) (room.trans hn)

noncomputable abbrev tree {k : ℕ} (W : Window k) (r t u : ℕ) := shape true (grow (branch W) r) t u

theorem order {k : ℕ} (W : Window k) (r t u : ℕ) :
    Fintype.card (HubNodes (tree W r t u) 4 0) = r+t+u+k+14 := by
  simp [tree,HubNodes,shape,extend,Tail.size,branch]; omega

theorem one_out {k : ℕ} (W : Window k) (sc : Scaffold W) (hi : HighCase W) (width : 3 ≤ k)
    {V : Type} [Fintype V] (R : V → V → Prop) (ht : Tournament R) (r t : ℕ)
    (space : 2*r+2*k+t+16 ≤ Fintype.card V) (degree : 2*r+2*k+2*t+14 ≤ Fintype.card V) :
    HubCopy R true (tree W r t 1) 4 0 := by
  let K := max (2*r+2*k+t+11) (2*r+2*k+2*t+9)
  have cert := marked (upper W sc hi r) true t 1 (fewer (r+(k+3)+t+1) (by omega)) (K := K)
    (by dsimp [K]; omega) (by dsimp [K]; omega)
  apply hub R ht true cert 4 0 <;> dsimp [K] <;> omega

end SumnerLocal.MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed.SecondSite.Interior

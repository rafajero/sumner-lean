import Sumner_AttachmentExamples

/-! Soundness of decision trees for the seven-vertex marked attachment.
Every leaf supplies seven distinct labels and six already oriented arcs. -/
namespace SumnerLocal.MixedBrooms.Attachment.Cover
open Finset
variable {V : Type} [Fintype V]

abbrev Arc (n : ℕ) := Fin n × Fin n
abbrev Facts (n : ℕ) := List (Arc n)

def Goal (R : V → V → Prop) (M : Finset V) (outward : Bool) : Prop :=
  ∃ g ∈ M, At R 2 1 (if outward then 0 else 1) (if outward then 1 else 0) g

/-- Slots 0 through m-1 are marked. Additional slots may also be marked. -/
def Ready (R : V → V → Prop) (M : Finset V) (outward : Bool) {n : ℕ}
    (m : ℕ) (known : Facts n) : Prop :=
  ∀ f : Fin n ↪ V, (∀ j, j.val < m → f j ∈ M) →
    (∀ e ∈ known, R (f e.1) (f e.2)) → Goal R M outward

inductive Certificate (n : ℕ)
  | leaf (g p c y a b w : Fin n)
  | fork (u v : Fin n) (forward backward : Certificate n)

private abbrev requirements {n : ℕ} (m : ℕ) (d : Bool) (A : Facts n)
    (g p c y a b w : Fin n) : Prop :=
  g.val < m ∧ [g,p,c,y,a,b,w].Nodup ∧
  (p,g) ∈ A ∧ (p,c) ∈ A ∧ (if d then (g,y) else (y,g)) ∈ A ∧
  (a,c) ∈ A ∧ (b,c) ∈ A ∧ (c,w) ∈ A

noncomputable def check {n : ℕ} (m : ℕ) (d : Bool) (A : Facts n) (t : Certificate n) : Bool :=
  Certificate.rec (motive := fun _ => Facts n → Bool)
    (fun g p c y a b w facts => decide (requirements m d facts g p c y a b w))
    (fun u v _ _ forward backward facts =>
      decide (u ≠ v) && forward ((u,v)::facts) && backward ((v,u)::facts)) t A

private theorem make_copy {R : V → V → Prop} {d : Bool} {g p c y a b w : V}
    (sep : [g,p,c,y,a,b,w].Nodup) (pg : R p g) (pc : R p c)
    (gy : if d then R g y else R y g) (ac : R a c) (bc : R b c) (cw : R c w) :
    At R 2 1 (if d then 0 else 1) (if d then 1 else 0) g := by
  classical
  simp only [List.nodup_cons,List.mem_cons,List.mem_singleton,not_or,List.not_mem_nil,
    not_false_eq_true,List.nodup_nil,and_true] at sep
  obtain ⟨⟨_,gc,gy',ga,gb,gw⟩,⟨_,py,pa,pb,_⟩,⟨cy,_,_,_⟩,⟨ya,yb,yw⟩,⟨ab,_⟩,_⟩ := sep
  have branch (I O : Finset V) (ok : ∀ v : V, v ≠ y → v ∉ I ∧ v ∉ O) :
      MixedCentre.At R 2 1 (fun v => v ∉ I ∧ v ∉ O) g := by
    refine ⟨p,c,{a,b},{w},ok _ py,ok _ cy,ok _ gy',(Ne.symm gc),pc,pg,card_pair ab,by simp,?_,?_⟩
    · intro z hz
      rcases mem_insert.mp hz with e | h
      · subst z; exact ⟨ok _ (Ne.symm ya),(Ne.symm pa),(Ne.symm ga),ac⟩
      · have e := mem_singleton.mp h; subst z; exact ⟨ok _ (Ne.symm yb),(Ne.symm pb),(Ne.symm gb),bc⟩
    · intro z hz; have e := mem_singleton.mp hz; subst z
      exact ⟨ok _ (Ne.symm yw),(Ne.symm gw),cw⟩
  cases d with
  | false => exact ⟨{y},∅,by simp,by simp,by simp,by simpa using gy,by simp,
      branch _ _ (by simp)⟩
  | true => exact ⟨∅,{y},by simp,by simp,by simp,by simp,by simpa using gy,
      branch _ _ (by simp)⟩

theorem sound {R : V → V → Prop} (ht : Tournament R) (M : Finset V) {n m : ℕ}
    (d : Bool) (t : Certificate n) (A : Facts n) (valid : check m d A t = true) :
    Ready R M d m A := by
  induction t generalizing A with
  | leaf g p c y a b w =>
    have h : requirements m d A g p c y a b w := of_decide_eq_true valid
    obtain ⟨marked,sep,pg,pc,gy,ac,bc,cw⟩ := h
    intro f hm facts
    have sep' : [f g,f p,f c,f y,f a,f b,f w].Nodup := sep.map f.injective
    refine ⟨f g,hm _ marked,make_copy sep' (facts _ pg) (facts _ pc) ?_ (facts _ ac) (facts _ bc) (facts _ cw)⟩
    cases d <;> exact facts _ gy
  | fork u v l r ihl ihr =>
    simp only [check,Bool.and_eq_true,decide_eq_true_eq] at valid
    obtain ⟨⟨ne,hl⟩,hr⟩ := valid
    intro f hm facts
    have extend {a b : Fin n} (hab : R (f a) (f b)) :
        ∀ e ∈ ((a,b)::A), R (f e.1) (f e.2) := by
      intro e he; rcases List.mem_cons.mp he with eq | old
      · subst e; exact hab
      · exact facts _ old
    by_cases uv : R (f u) (f v)
    · exact ihl _ hl f hm (extend uv)
    · exact ihr _ hr f hm (extend ((ht _ _).mpr ⟨fun e => ne (f.injective e.symm),uv⟩))

/-- Compare two slots. If the arc is backwards, relabel by an explicit
permutation preserving every old fact and membership in the marked range. -/
theorem order_slots {R : V → V → Prop} (ht : Tournament R) {M : Finset V} {n m : ℕ}
    {d : Bool} {A : Facts n} (u v : Fin n) (σ : Equiv.Perm (Fin n))
    (ne : u ≠ v) (flip : σ u = v ∧ σ v = u)
    (marks : ∀ j : Fin n, j.val < m → (σ j).val < m)
    (reuse : ∀ e ∈ A, (σ e.1,σ e.2) ∈ A)
    (next : Ready R M d m ((u,v)::A)) : Ready R M d m A := by
  intro f hm facts
  by_cases uv : R (f u) (f v)
  · apply next f hm
    intro e he; rcases List.mem_cons.mp he with eq | old
    · subst e; exact uv
    · exact facts _ old
  · apply next (σ.toEmbedding.trans f) (fun j h => hm _ (marks j h))
    intro e he; rcases List.mem_cons.mp he with eq | old
    · subst e; change R (f (σ u)) (f (σ v)); rw [flip.1,flip.2]
      exact (ht _ _).mpr ⟨fun eq => ne (f.injective eq.symm),uv⟩
    · exact facts _ (reuse _ old)

/-- Choose m marked vertices and t other vertices, in that order. -/
theorem start {R : V → V → Prop} {M : Finset V} {d : Bool} {m t : ℕ}
    (hm : m ≤ M.card) (hv : m+t ≤ Fintype.card V)
    (cert : Ready R M d m ([] : Facts (m+t))) : Goal R M d := by
  classical
  obtain ⟨P,hP,cp⟩ := le_card_iff_exists_subset_card.mp hm
  have room : t ≤ Pᶜ.card := by rw [card_compl,cp]; omega
  obtain ⟨Q,hQ,cq⟩ := le_card_iff_exists_subset_card.mp room
  let a := (Fintype.equivFinOfCardEq ((Fintype.card_coe P).trans cp)).symm
  let b := (Fintype.equivFinOfCardEq ((Fintype.card_coe Q).trans cq)).symm
  let place (j : Fin (m+t)) : V := if h : j.val < m then (a ⟨j,h⟩).val
    else (b ⟨j.val-m,by have := j.isLt; omega⟩).val
  have inj : Function.Injective place := by
    intro i j eq; apply Fin.ext
    simp only [place] at eq
    split at eq <;> split at eq
    · have h := a.injective (Subtype.ext eq); exact congrArg (fun j : Fin m => j.val) h
    · exact False.elim ((Finset.mem_compl.mp (hQ (b _).property)) (eq ▸ (a _).property))
    · exact False.elim ((Finset.mem_compl.mp (hQ (b _).property)) (eq.symm ▸ (a _).property))
    · have h := b.injective (Subtype.ext eq); have h' := congrArg Fin.val h; dsimp at h'; omega
  apply cert ⟨place,inj⟩
  · intro j hj; change place j ∈ M; simp only [place,dif_pos hj]; exact hP (a _).property
  · simp

end SumnerLocal.MixedBrooms.Attachment.Cover

import Sumner_LeafSlots

namespace SumnerLocal.MixedBrooms.Attachment.Turn.Labels.LeafSlots
open Finset Graft

private noncomputable abbrev Block (e d : Bool) := Fin (needed e d - 1)

/-- The exceptional order-four block is a directed triangle above a sink.
The remaining three blocks are transitive. -/
private noncomputable def inside (e d : Bool) (i j : Block e d) : Bool :=
  if !e && !d && i.val < 3 && j.val < 3 then (i.val+1)%3 == j.val else i.val < j.val

private theorem inside_law (e d : Bool) : Tournament (fun i j => inside e d i j = true) := by
  cases e <;> cases d <;> unfold Tournament <;> decide

private noncomputable def host (e d : Bool) (k : ℕ) (x y : Block e d ⊕ Fin k) : Prop :=
  Sum.elim (fun i => Sum.elim (fun j => inside e d i j = true) (fun _ => e = false) y)
    (fun i => Sum.elim (fun _ => e = true) (fun j => i < j) y) x

private theorem host_law (e d : Bool) (k : ℕ) : Tournament (host e d k) := by
  intro x y; cases x <;> cases y
  · simp only [host,Sum.elim,ne_eq,Sum.inl.injEq]; exact inside_law e d _ _
  · cases e <;> simp [host,Sum.elim]
  · cases e <;> simp [host,Sum.elim]
  · simp only [host,Sum.elim,ne_eq,Sum.inr.injEq]; omega

private noncomputable def allowed (e d : Bool) (x y : Option (Block e d)) : Bool :=
  x.elim (y.elim true (fun _ => e)) (fun i => y.elim (!e) (inside e d i))

private noncomputable def project {B X : Type} : B ⊕ X → Option B := Sum.elim some (fun _ => none)
private noncomputable def apart {B : Type} [DecidableEq B] (x y : Option B) : Bool := x.isNone || x != y

private theorem preserves {e d : Bool} {k : ℕ} {x y : Block e d ⊕ Fin k} (h : host e d k x y) :
    allowed e d (project x) (project y) = true := by
  cases x <;> cases y <;> cases e <;> simp_all [project,host,allowed,Sum.elim,Option.elim]

private theorem distinct_slots {B X : Type} [DecidableEq B] {x y : B ⊕ X} (h : x ≠ y) :
    apart (project x) (project y) = true := by
  cases x <;> cases y <;> simp_all [project,apart,Sum.elim]

private noncomputable def follow (s : Bool) {B : Type} (R : B → B → Bool) (x y : B) : Bool :=
  if s then R x y else R y x

private theorem preserves_dir {e d s : Bool} {k : ℕ} {x y : Block e d ⊕ Fin k}
    (h : orient (host e d k) s x y) :
    follow s (allowed e d) (project x) (project y) = true := by
  cases s <;> exact preserves h

private theorem every_option {B : Type} {P : Option B → Prop} :
    (∀ x, P x) ↔ P none ∧ ∀ x, P (some x) :=
  ⟨fun h => ⟨h none,fun x => h (some x)⟩,fun h x => x.casesOn h.1 h.2⟩

set_option maxRecDepth 20000 in
/-- Collapse the unmarked block to none. Distinct marked positions remain
distinct after projection. The four relevant roles already give a contradiction. -/
private theorem no_four (e d : Bool) : ∀ (i : Block e d) (g p y : Option (Block e d)),
    let u := some i
    (apart u g && apart u p && apart u y && apart g p && apart g y && apart p y &&
      follow e (allowed e d) u g && allowed e d p g && follow d (allowed e d) g y) = false := by
  cases e <;> cases d <;> simp only [every_option] <;> decide

private theorem no_copy {e d : Bool} {k : ℕ} (i : Block e d) :
    ¬Copy (stem (forkShape d) e 1) _ (host e d k) (.inl i) := by
  intro cp
  obtain ⟨g,p,c,y,a,b,z,nd,ug,pg,_,gy,_⟩ := raw_iff.mpr cp
  let u : Block e d ⊕ Fin k := .inl i
  have sel : ([0,1,2,4] : List (Fin 8)).Nodup := by decide
  have four : [u,g,p,y].Nodup := sel.map (List.nodup_iff_injective_get.mp nd)
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or,
    List.nodup_nil,and_true] at four
  have bad := no_four e d i (project g) (project p) (project y)
  change (_ && _ && _ && _ && _ && _ && _ && _ && _) = false at bad
  change orient (host e d k) e u g at ug
  have iu : project u = some i := rfl
  rw [← iu] at bad
  simp only [distinct_slots (show u ≠ g by tauto),distinct_slots (show u ≠ p by tauto),
    distinct_slots (show u ≠ y by tauto),distinct_slots (show g ≠ p by tauto),
    distinct_slots (show g ≠ y by tauto),distinct_slots (show p ≠ y by tauto),
    preserves_dir ug,preserves pg,preserves_dir gy] at bad
  contradiction

/-- Any guaranteed mark count, even with an arbitrarily high size cutoff,
must be at least the specified entry of the table. -/
theorem lower {e d : Bool} {m N : ℕ} (good : Guaranteed (Copy (stem (forkShape d) e 1)) m N) :
    needed e d ≤ m := by
  classical
  by_contra h
  let inc : Block e d ↪ Block e d ⊕ Fin N := ⟨Sum.inl,Sum.inl_injective⟩
  obtain ⟨v,hv,cp⟩ := good _ _ (host_law e d N) (univ.map inc)
    (by simp [Block]; omega) (by simp)
  obtain ⟨i,_,rfl⟩ := mem_map.mp hv
  exact no_copy i cp

theorem exact_marks (e d : Bool) (m N : ℕ) (size : 14 ≤ N) :
    Guaranteed (Copy (stem (forkShape d) e 1)) m N ↔ needed e d ≤ m := by
  refine ⟨lower,?_⟩
  intro enough U _ R ht M hm room
  exact upper e d U R ht M (enough.trans hm) (size.trans room)

end SumnerLocal.MixedBrooms.Attachment.Turn.Labels.LeafSlots

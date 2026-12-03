import Sumner_PaiParaAvo

namespace SumnerLocal.ReverseAttachment.SecondCopy
open Cell Venue Mark

/-- The six named roles, followed by all the outward leaves at h. -/
inductive Role (k : Nat) where
  | h | g | p | c | x | y | leaf (j : Fin k)
  deriving DecidableEq

/-- The indicated map is a subgraph embedding of the flattened or original
tree. The differing edges are exactly x,y → p versus c → x,y. -/
def Copy {A : Type} {k} (R : A → A → Prop) (flat : Bool) (v : Role k → A) : Prop :=
  (∀ ⦃i j⦄, v i = v j → i = j) ∧
  R (v .h) (v .g) ∧ R (v .p) (v .g) ∧ R (v .c) (v .p) ∧
  (if flat then R (v .x) (v .p) ∧ R (v .y) (v .p)
   else R (v .c) (v .x) ∧ R (v .c) (v .y)) ∧
  ∀ j, R (v .h) (v (.leaf j))

def originalFlat {k} : Role k → Venue k
  | .h => anchor | .g => inside orig | .p => inside old
  | .c => inside (mark a) | .x => inside (mark b) | .y => inside (mark d)
  | .leaf j => extra j

abbrev Local (k : Nat) := Cell (Fin (k+4))
abbrev Complete {A : Type} (R : A → A → Prop) := ∀ i j, i ≠ j → R i j ∨ R j i

private def quartet {k} (w : Fin (k+4)) : Bool → Bool → Local k
  | false,false => mark a | false,true => mark b
  | true,false => mark d | true,true => free w

/-- If g cannot stay at its original site, the old p and the old g both
point to every free vertex. No orientations amongst the marks are assumed. -/
theorem forced {k} {R : Local k → Local k → Prop} (tot : Complete R)
    (pg : R old orig) (mp : ∀ m, R (mark m) old) (bad : ¬ At R orig) :
    (∀ w, R old (free w)) ∧ (∀ w, R orig (free w)) := by
  have pw (w : Fin (k+4)) : R old (free w) := by
    rcases tot old (free w) (by simp) with good | wp
    · exact good
    apply False.elim
    apply bad
    have qo (s t : Bool) : R (quartet w s t) old := by
      cases s <;> cases t <;> first | exact wp | exact mp _
    have winner (s : Bool) : ∃ t : Bool, R (quartet w s t) (quartet w s (!t)) := by
      rcases tot (quartet w s false) (quartet w s true) (by cases s <;> simp [quartet]) with h | h
      · exact ⟨false,h⟩
      · exact ⟨true,h⟩
    obtain ⟨i,hi⟩ := winner false
    obtain ⟨j,hj⟩ := winner true
    rcases tot (quartet w false i) (quartet w true j) (by cases i <;> cases j <;> simp [quartet]) with h | h
    · exact ⟨old,quartet w false i,quartet w false (!i),quartet w true j,
        by cases i <;> cases j <;> simp [Apart,quartet],pg,qo _ _,hi,h⟩
    · exact ⟨old,quartet w true j,quartet w true (!j),quartet w false i,
        by cases i <;> cases j <;> simp [Apart,quartet],pg,qo _ _,hj,h⟩
  refine ⟨pw,?_⟩
  intro w
  rcases tot orig (free w) (by simp) with good | wg
  · exact good
  apply False.elim
  apply bad
  let i : Fin (k+4) := ⟨0,by omega⟩
  let j : Fin (k+4) := ⟨1,by omega⟩
  let l : Fin (k+4) := ⟨2,by omega⟩
  have h1 : i ≠ j := by intro e; have eq := congrArg Fin.val e; contradiction
  have h2 : i ≠ l := by intro e; have eq := congrArg Fin.val e; contradiction
  have h3 : j ≠ l := by intro e; have eq := congrArg Fin.val e; change 1 = 2 at eq; contradiction
  obtain ⟨x,y,hwx,hwy,hxy⟩ := two_others h1 h2 h3 w
  exact ⟨free w,old,free x,free y,by simp [Apart,hwx,hwy,hxy],wg,pw _,pw _,pw _⟩

/-- Fixing the same h and all k of its outward leaves, a previous local
repair already gives a full copy of the original tree. -/
theorem extend_fixed {k} {R : Venue k → Venue k → Prop}
    (flat : Copy R true originalFlat) (works : At (fun i j => R (inside i) (inside j)) orig) :
    ∃ v : Role k → Venue k, Copy R false v := by
  obtain ⟨p,c,x,y,dist,pg,cp,cx,cy⟩ := works
  obtain ⟨d1,d2,d3,d4,d5,d6,d7,d8,d9,d10⟩ := dist
  let v : Role k → Venue k
    | .h => anchor | .g => inside orig | .p => inside p | .c => inside c
    | .x => inside x | .y => inside y | .leaf j => extra j
  refine ⟨v,?_,flat.2.1,pg,cp,⟨cx,cy⟩,flat.2.2.2.2.2⟩
  intro i j e
  cases i <;> cases j <;> simp_all [v] <;> subst_vars <;> contradiction

private def f0 (k : Nat) : Fin (k+4) := ⟨0,by omega⟩
private def f1 (k : Nat) : Fin (k+4) := ⟨1,by omega⟩
private def f2 (k : Nat) : Fin (k+4) := ⟨2,by omega⟩
private def f3 (k : Nat) : Fin (k+4) := ⟨3,by omega⟩
private def rest {k} (j : Fin k) : Fin (k+4) := ⟨j.val+4,by omega⟩

/-- Construct both copies at the new anchor. They agree at h, g and all
its leaves. The supplied external leaf sites may be old or newly chosen. -/
theorem rebuild {k} {R : Venue k → Venue k → Prop}
    (mp : ∀ m, R (inside (mark m)) (inside old))
    (pw : ∀ w, R (inside old) (inside (free w)))
    (gw : ∀ w, R (inside orig) (inside (free w)))
    (u v : Fin (k+4)) (uv : R (inside (free u)) (inside (free v)))
    (order : (u = f0 k ∧ v = f1 k) ∨ (u = f1 k ∧ v = f0 k))
    (reuse : Bool)
    (leaves : ∀ j : Fin k, R (inside orig) (if reuse then extra j else inside (free (rest j)))) :
    ∃ f t, Copy R true f ∧ Copy R false t ∧ f .h = inside orig ∧
      t .h = f .h ∧ t .g = f .g ∧ (∀ j, t (.leaf j) = f (.leaf j)) ∧
      (∀ j, t (.leaf j) = (if reuse then extra j else inside (free (rest j)))) := by
  let leaf (j : Fin k) : Venue k := if reuse then extra j else inside (free (rest j))
  let f : Role k → Venue k
    | .h => inside orig | .g => inside (free v) | .p => inside old
    | .c => inside (mark a) | .x => inside (mark b) | .y => inside (mark d)
    | .leaf j => leaf j
  let t : Role k → Venue k
    | .h => inside orig | .g => inside (free v) | .p => inside (free u)
    | .c => inside old | .x => inside (free (f2 k)) | .y => inside (free (f3 k))
    | .leaf j => leaf j
  have fin_eq {n : Nat} (i j : Fin n) : (i = j) ↔ i.val = j.val :=
    ⟨congrArg Fin.val, Fin.ext⟩
  have inj (i j : Role k) : (f i = f j → i = j) ∧ (t i = t j → i = j) := by
    rcases order with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> cases reuse <;> cases i <;> cases j <;>
      simp [f,t,leaf,fin_eq,rest,f0,f1,f2,f3] <;> omega
  exact ⟨f,t,⟨fun {i j} => (inj i j).1,gw _,pw _,mp _,⟨mp _,mp _⟩,leaves⟩,
    ⟨fun {i j} => (inj i j).2,gw _,uv,pw _,⟨pw _,pw _⟩,leaves⟩,rfl,rfl,rfl,fun _ => rfl,fun _ => rfl⟩

abbrev Rel {k} (B : Venue k → Venue k → Bool) := fun i j => B i j = true

/-- Actual outdegree at the original g position; degree from round six
omits only the original anchor, which is included separately here. -/
def outAtG {k} (B : Venue k → Venue k → Bool) :=
  degree (B (inside orig)) + bit (B (inside orig) anchor)

private theorem choosePair {k} {R : Venue k → Venue k → Prop} (tot : Complete R) :
    ∃ u v, R (inside (free u)) (inside (free v)) ∧
      ((u = f0 k ∧ v = f1 k) ∨ (u = f1 k ∧ v = f0 k)) := by
  have ne : (inside (free (f0 k)) : Venue k) ≠ inside (free (f1 k)) := by
    intro e
    have he := congrArg Fin.val (Cell.free.inj (Venue.inside.inj e))
    contradiction
  rcases tot _ _ ne with h | h
  · exact ⟨_,_,h,Or.inl ⟨rfl,rfl⟩⟩
  · exact ⟨_,_,h,Or.inr ⟨rfl,rfl⟩⟩

theorem second_after_failure {k} (B : Venue k → Venue k → Bool) (tot : Complete (Rel B))
    (flat : Copy (Rel B) true originalFlat)
    (bad : ¬ At (fun i j => B (inside i) (inside j) = true) orig) :
    k+4 ≤ outAtG B ∧ ∃ f t : Role k → Venue k,
      Copy (Rel B) true f ∧ Copy (Rel B) false t ∧ f .h = inside orig ∧
      t .h = f .h ∧ t .g = f .g ∧ ∀ j, t (.leaf j) = f (.leaf j) := by
  have mp (m : Mark) : B (inside (mark m)) (inside old) = true := by
    cases m with
    | a => exact flat.2.2.2.1
    | b => exact flat.2.2.2.2.1.1
    | d => exact flat.2.2.2.2.1.2
  obtain ⟨pw,gw⟩ := forced (R:=fun i j => B (inside i) (inside j) = true)
    (fun i j ne => tot _ _ (fun e => ne (Venue.inside.inj e))) flat.2.2.1 mp bad
  have freeAll : (fun w => B (inside orig) (inside (free w))) = (fun _ => true) := funext gw
  refine ⟨?_,?_⟩
  · simp only [outAtG,degree,freeAll,tally_const]; simp; omega
  · obtain ⟨u,v,uv,order⟩ := choosePair tot
    obtain ⟨f,t,hf,ht,atG,hh,hg,hl,_⟩ :=
      rebuild (R:=Rel B) mp pw gw u v uv order false (fun j => gw (rest j))
    exact ⟨f,t,hf,ht,atG,hh,hg,hl⟩

/-- A flattened copy suffices in any tournament with this many unused
vertices. All edges are arbitrary except completeness and the flattened tree. -/
theorem from_flat {k} (B : Venue k → Venue k → Bool) (tot : Complete (Rel B))
    (flat : Copy (Rel B) true originalFlat) : ∃ t : Role k → Venue k, Copy (Rel B) false t := by
  by_cases h : At (fun i j => B (inside i) (inside j) = true) orig
  · exact extend_fixed flat h
  · obtain ⟨_,_,t,_,ht,_⟩ := second_after_failure B tot flat h
    exact ⟨t,ht⟩

/-- Same implication on an arbitrary vertex type. The chart labels the
flattened copy and its k+4 distinct unused vertices in that type. -/
theorem in_host {k} {A : Type} (G : A → A → Bool)
    (tot : Complete (fun i j => G i j = true)) (loc : Venue k → A)
    (inj : ∀ ⦃i j⦄, loc i = loc j → i = j)
    (flat : Copy (fun i j => G (loc i) (loc j) = true) true originalFlat) :
    ∃ t : Role k → A, Copy (fun i j => G i j = true) false t := by
  let B (i j : Venue k) := G (loc i) (loc j)
  obtain ⟨t,hi,hg,hp,hc,hxy,hl⟩ := from_flat B
    (fun i j ne => tot _ _ (fun e => ne (inj e))) flat
  exact ⟨fun j => loc (t j),fun {i j} e => hi (inj e),hg,hp,hc,hxy,hl⟩

/-- In the specific extremal family, the outward leaves even keep their
old images. The new anchor has outdegree 2n−5 (n=k+6). -/
theorem sharp_reanchored (k : Nat) :
    outAtG (Sharp.arc (k:=k)) = 2*k+7 ∧
    ∃ f t : Role k → Venue k, Copy (Rel Sharp.arc) true f ∧ Copy (Rel Sharp.arc) false t ∧
      f .h = inside orig ∧ t .h = f .h ∧ t .g = f .g ∧
      (∀ j, t (.leaf j) = f (.leaf j)) ∧ ∀ j, t (.leaf j) = extra j := by
  constructor
  · simp [outAtG,degree,Sharp.arc,Sharp.cellArc,tally_const,bit]; omega
  · exact rebuild (R:=Rel Sharp.arc) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
      (f0 k) (f1 k) (by rfl) (Or.inl ⟨rfl,rfl⟩) true (fun _ => rfl)

/-- Oriented edges of the flattened tree, independent of the tournament. -/
def flatArc {k} : Role k → Role k → Prop
  | .h, .g | .p, .g | .c, .p | .x, .p | .y, .p | .h, .leaf _ => True
  | _, _ => False

theorem flat_copy_iff {k} {A} (R : A → A → Prop) (v : Role k → A) :
    Copy R true v ↔ (∀ ⦃i j⦄, v i = v j → i = j) ∧
      ∀ i j, flatArc i j → R (v i) (v j) := by
  constructor
  · rintro ⟨inj,hg,pg,cp,⟨xp,yp⟩,hl⟩
    refine ⟨inj,?_⟩
    intro i j e
    cases i <;> cases j <;> simp [flatArc] at e <;> first
      | exact hg | exact pg | exact cp | exact xp | exact yp | exact hl _
  · rintro ⟨inj,e⟩
    exact ⟨inj,e _ _ trivial,e _ _ trivial,e _ _ trivial,
      ⟨e _ _ trivial,e _ _ trivial⟩,fun j => e _ (.leaf j) trivial⟩

def adjacent {k} (i j : Role k) := flatArc i j ∨ flatArc j i

/-- h--g--p is a spine: every other vertex has a unique neighbour, at
one of its ends. In particular every vertex is within two edges of g. -/
theorem flat_spine (k) :
    adjacent (Role.h : Role k) .g ∧ adjacent (Role.g : Role k) .p ∧
    ¬ adjacent (Role.h : Role k) .p ∧
    ∀ s : Role k, s ≠ .h → s ≠ .g → s ≠ .p → ∃ v, (v = .h ∨ v = .p) ∧
      ∀ t, adjacent s t ↔ t = v := by
  refine ⟨Or.inl trivial,Or.inr trivial,by simp [adjacent,flatArc],?_⟩
  intro s eh eg ep
  cases s with
  | h => exact (eh rfl).elim
  | g => exact (eg rfl).elim
  | p => exact (ep rfl).elim
  | c | x | y => exact ⟨.p,Or.inr rfl,fun t => by cases t <;> simp [adjacent,flatArc]⟩
  | leaf j => exact ⟨.h,Or.inl rfl,fun t => by cases t <;> simp [adjacent,flatArc]⟩

#print axioms flat_copy_iff
#print axioms flat_spine
#print axioms choosePair
#print axioms forced
#print axioms extend_fixed
#print axioms rebuild
#print axioms second_after_failure
#print axioms from_flat
#print axioms in_host
#print axioms sharp_reanchored
end SumnerLocal.ReverseAttachment.SecondCopy

import Sumner_SegundaCopia

namespace SumnerLocal.ReverseAttachment.MixedLeaves
open Cell Venue Mark SecondCopy
variable {A : Type} {k : Nat}

abbrev InjectiveOnRoles (v : Role k → A) := ∀ ⦃i j⦄, v i = v j → i = j

/-- true means that this leaf points into h. Only the two cherry edges
change between the flattened and restored trees. -/
def Mixed (R : A → A → Prop) (inward : Fin k → Bool) (flat : Bool) (v : Role k → A) :=
  InjectiveOnRoles v ∧ R (v .h) (v .g) ∧ R (v .p) (v .g) ∧ R (v .c) (v .p) ∧
    (if flat then R (v .x) (v .p) ∧ R (v .y) (v .p)
     else R (v .c) (v .x) ∧ R (v .c) (v .y)) ∧
    ∀ j, if inward j then R (v (.leaf j)) (v .h) else R (v .h) (v (.leaf j))

abbrev Strict (R : A → A → Prop) := ∀ i j, R i j → ¬ R j i

/-- Exactly as many distinct in-neighbours as there are incoming leaves.
Values on other indices are immaterial. -/
def Supply (R : A → A → Prop) (h : A) (s : Fin k → Bool) (L : Fin k → A) :=
  (∀ j, s j = true → R (L j) h) ∧
  ∀ i j, s i = true → s j = true → L i = L j → i = j

/-- After failure with g fixed, every free vertex beats every mark,
and the original g beats every mark. -/
theorem marked_arcs {R : Local k → Local k → Prop} (tot : Complete R) (pg : R old orig)
    (mp : ∀ m, R (mark m) old) (bad : ¬ At R orig) :
    (∀ w m, R (free w) (mark m)) ∧ ∀ m, R orig (mark m) := by
  have distinct (m : Mark) : m ≠ next m ∧ m ≠ prev m ∧ next m ≠ prev m := by
    cases m <;> decide
  have fork (m i j : Mark) (hmi : m ≠ i) (hmj : m ≠ j) (hij : i ≠ j)
      (hi : R (mark m) (mark i)) (hj : R (mark m) (mark j)) : False :=
    bad ⟨old,mark m,mark i,mark j,by simp [Apart,hmi,hmj,hij],pg,mp m,hi,hj⟩
  have win (m : Mark) : ∃ i, m ≠ i ∧ R (mark m) (mark i) := by
    obtain ⟨hmn,hmv,hnv⟩ := distinct m
    rcases tot (mark m) (mark (next m)) (by simp [hmn]) with h | hnm
    · exact ⟨_,hmn,h⟩
    rcases tot (mark m) (mark (prev m)) (by simp [hmv]) with h | hvm
    · exact ⟨_,hmv,h⟩
    rcases tot (mark (next m)) (mark (prev m)) (by simp [hnv]) with h | h
    · exact (fork _ _ _ (Ne.symm hmn) hnv hmv hnm h).elim
    · exact (fork _ _ _ (Ne.symm hmv) (Ne.symm hnv) hmn hvm h).elim
  have fm (w : Fin (k+4)) (m : Mark) : R (free w) (mark m) := by
    rcases tot (free w) (mark m) (by simp) with h | h
    · exact h
    obtain ⟨i,ne,hi⟩ := win m
    exact (bad ⟨old,mark m,free w,mark i,by simp [Apart,ne],pg,mp m,h,hi⟩).elim
  refine ⟨fm,?_⟩
  intro m
  rcases tot orig (mark m) (by simp) with h | h
  · exact h
  obtain ⟨hn,hv,hnv⟩ := distinct m
  let w : Fin (k+4) := ⟨0,by omega⟩
  exact (bad ⟨mark m,free w,mark (next m),mark (prev m),by simp [Apart,hn,hv,hnv],
    h,fm _ _,fm _ _,fm _ _⟩).elim

/-- Build the entire outward copy in the out-neighbourhood of the new
hub, apart from that hub itself. The old parent and old hub are both free. -/
theorem outward_core {R : Venue k → Venue k → Prop} (tot : Complete R)
    (mp : ∀ m, R (inside (mark m)) (inside old)) (pg : R (inside old) (inside orig))
    (bad : ¬ At (fun i j => R (inside i) (inside j)) orig) :
    ∃ v : Role k → Venue k, Copy R false v ∧ v .h = inside orig ∧
      ∀ i, i ≠ .h → R (v .h) (v i) := by
  have ct : Complete (fun i j => R (inside i) (inside j)) :=
    fun i j h => tot _ _ (fun e => h (Venue.inside.inj e))
  obtain ⟨_,gw⟩ := forced ct pg mp bad
  obtain ⟨fm,gm⟩ := marked_arcs ct pg mp bad
  let z0 : Fin (k+4) := ⟨0,by omega⟩
  let z1 : Fin (k+4) := ⟨1,by omega⟩
  let tail (j : Fin k) : Fin (k+4) := ⟨j.val+2,by omega⟩
  have ab := tot (inside (mark a)) (inside (mark b)) (by simp)
  obtain ⟨p,g,hpg,marks⟩ : ∃ p g : Mark, R (inside (mark p)) (inside (mark g)) ∧
      ((p = a ∧ g = b) ∨ (p = b ∧ g = a)) := by
    rcases ab with h | h
    · exact ⟨a,b,h,Or.inl ⟨rfl,rfl⟩⟩
    · exact ⟨b,a,h,Or.inr ⟨rfl,rfl⟩⟩
  have zz := tot (inside (free z0)) (inside (free z1))
    (fun e => Nat.noConfusion (congrArg Fin.val (Cell.free.inj (Venue.inside.inj e))))
  obtain ⟨u,w,huw,order⟩ : ∃ u w, R (inside (free u)) (inside (free w)) ∧
      ((u = z0 ∧ w = z1) ∨ (u = z1 ∧ w = z0)) := by
    rcases zz with h | h
    · exact ⟨z0,z1,h,Or.inl ⟨rfl,rfl⟩⟩
    · exact ⟨z1,z0,h,Or.inr ⟨rfl,rfl⟩⟩
  let v : Role k → Venue k
    | .h => inside orig | .p => inside (mark p) | .g => inside (mark g)
    | .c => inside (free u) | .x => inside (mark d) | .y => inside (free w)
    | .leaf j => inside (free (tail j))
  have finEq {n} (i j : Fin n) : (i = j) ↔ i.val = j.val := ⟨congrArg Fin.val,Fin.ext⟩
  have inject : InjectiveOnRoles v := by
    intro i j
    rcases marks with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> rcases order with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
      cases i <;> cases j <;> simp [v,tail,z0,z1,finEq] <;> omega
  refine ⟨v,⟨inject,gm _,hpg,fm _ _,⟨fm _ _,huw⟩,fun _ => gw _⟩,rfl,?_⟩
  intro i ne; cases i <;> first | exact (ne rfl).elim | exact gm _ | exact gw _

private def replace (s : Fin k → Bool) (L : Fin k → A) (v : Role k → A) : Role k → A
  | .leaf j => if s j then L j else v (.leaf j)
  | i => v i

/-- An in-neighbour cannot coincide with the hub or with any of its
out-neighbours. Thus inward leaves can be inserted simultaneously. -/
theorem insert_incoming {R : A → A → Prop} (asym : Strict R) (s : Fin k → Bool)
    (v : Role k → A) (full : Copy R false v) (outAll : ∀ i, i ≠ .h → R (v .h) (v i))
    (L : Fin k → A) (donors : Supply R (v .h) s L) :
    ∃ t, Mixed R s false t ∧ t .h = v .h ∧ ∀ j, s j = true → t (.leaf j) = L j := by
  obtain ⟨iv,hg,pg,cp,hxy,hl⟩ := full
  have fresh (j : Fin k) (hj : s j = true) (i : Role k) : L j ≠ v i := by
    intro e
    have incoming := donors.1 j hj
    rw [e] at incoming
    by_cases hh : i = .h
    · subst i; exact asym _ _ incoming incoming
    · exact asym _ _ incoming (outAll i hh)
  have inj : InjectiveOnRoles (replace s L v) := by
    intro i j he
    cases i <;> cases j <;> simp only [replace] at he <;> first
      | rfl
      | exact iv he
      | split at he <;> first | exact iv he | exact (fresh _ (by assumption) _ he).elim
                                     | exact (fresh _ (by assumption) _ he.symm).elim
      | skip
    rename_i i j
    split at he <;> split at he
    · exact congrArg Role.leaf (donors.2 i j (by assumption) (by assumption) he)
    · exact (fresh i (by assumption) _ he).elim
    · exact (fresh j (by assumption) _ he.symm).elim
    · exact iv he
  refine ⟨replace s L v,⟨inj,hg,pg,cp,hxy,?_⟩,rfl,?_⟩
  · intro j; cases e : s j <;> simp [replace,e,hl j,donors.1 j]
  · intro j hj; simp [replace,hj]


/-- Repair with the original g uses only interior sites, so all signed
edges at h can be left exactly as they were. -/
theorem keep_hub {R : Venue k → Venue k → Prop} {s : Fin k → Bool}
    (flat : Mixed R s true originalFlat) (ok : At (fun i j => R (inside i) (inside j)) orig) :
    ∃ t : Role k → Venue k, Mixed R s false t := by
  obtain ⟨p,c,x,y,dist,pg,cp,cx,cy⟩ := ok
  obtain ⟨d1,d2,d3,d4,d5,d6,d7,d8,d9,d10⟩ := dist
  let t : Role k → Venue k
    | .h => anchor | .g => inside orig | .p => inside p | .c => inside c
    | .x => inside x | .y => inside y | .leaf j => extra j
  refine ⟨t,?_,flat.2.1,pg,cp,⟨cx,cy⟩,flat.2.2.2.2.2⟩
  intro i j e
  cases i <;> cases j <;> simp_all [t] <;> subst_vars <;> contradiction

theorem at_new_hub {R : Venue k → Venue k → Prop} (tot : Complete R) (asym : Strict R)
    (s : Fin k → Bool) (flat : Mixed R s true originalFlat)
    (bad : ¬ At (fun i j => R (inside i) (inside j)) orig)
    (L : Fin k → Venue k) (supply : Supply R (inside orig) s L) :
    ∃ t, Mixed R s false t ∧ t .h = inside orig ∧ ∀ j, s j = true → t (.leaf j) = L j := by
  have mp (m : Mark) : R (inside (mark m)) (inside old) := by
    cases m with
    | a => exact flat.2.2.2.1
    | b => exact flat.2.2.2.2.1.1
    | d => exact flat.2.2.2.2.1.2
  obtain ⟨v,full,hub,allout⟩ := outward_core tot mp flat.2.2.1 bad
  obtain ⟨t,mt,ht,lt⟩ := insert_incoming asym s v full allout L (hub.symm ▸ supply)
  exact ⟨t,mt,ht.trans hub,lt⟩

/-- Necessary and sufficient condition for pinning h at G after failure. -/
theorem pinned_iff {R : Venue k → Venue k → Prop} (tot : Complete R) (asym : Strict R)
    (s : Fin k → Bool) (flat : Mixed R s true originalFlat)
    (bad : ¬ At (fun i j => R (inside i) (inside j)) orig) :
    (∃ t, Mixed R s false t ∧ t .h = inside orig) ↔ ∃ L, Supply R (inside orig) s L := by
  constructor
  · rintro ⟨t,mt,hub⟩
    refine ⟨fun j => t (.leaf j),?_,?_⟩
    · intro j hj
      have edge := mt.2.2.2.2.2 j
      simpa [hj,hub] using edge
    · intro i j _ _ eq
      exact Role.leaf.inj (mt.1 eq)
  · rintro ⟨L,hs⟩
    obtain ⟨t,mt,hub,_⟩ := at_new_hub tot asym s flat bad L hs
    exact ⟨t,mt,hub⟩

/-- Order the inward leaves first. Indices 0 and 1 can use the original
h and p, since both point to the original g. -/
def firstIn (r : Nat) {k} (j : Fin k) := decide (j.val < r)
def twoSites {k} (j : Fin k) : Venue k := if j.val = 0 then anchor else inside old

theorem two_sources {R : Venue k → Venue k → Prop} {s : Fin k → Bool}
    (flat : Mixed R s true originalFlat) (atMost : ∀ j, s j = true → j.val < 2) :
    Supply R (inside orig) s twoSites := by
  constructor
  · intro j _; unfold twoSites
    split
    · exact flat.2.1
    · exact flat.2.2.1
  · intro i j hi hj eq
    have il := atMost i hi
    have jl := atMost j hj
    apply Fin.ext
    by_cases iz : i.val = 0 <;> by_cases jz : j.val = 0
    · omega
    · simp [twoSites,iz,jz] at eq
    · simp [twoSites,iz,jz] at eq
    · omega

/-- With at most two reversed leaves, failure at the original g guarantees
a full copy with the reversed leaves at the two explicit sites. -/
theorem pinned_two {R : Venue k → Venue k → Prop} (tot : Complete R) (asym : Strict R)
    (r : Nat) (hr : r ≤ 2) (flat : Mixed R (firstIn r) true originalFlat)
    (bad : ¬ At (fun i j => R (inside i) (inside j)) orig) :
    ∃ t, Mixed R (firstIn r) false t ∧ t .h = inside orig ∧
      ∀ j : Fin k, j.val < r → t (.leaf j) = twoSites j := by
  have small (j : Fin k) (e : firstIn r j = true) : j.val < 2 := by
    have lt : j.val < r := by simpa [firstIn] using e
    omega
  obtain ⟨t,mt,hh,le⟩ := at_new_hub tot asym (firstIn r) flat bad twoSites (two_sources flat small)
  exact ⟨t,mt,hh,fun j hj => le j (by simp [firstIn,hj])⟩

/-- The old parent is a second possible hub. Its three marked in-neighbours
are left free by this outward copy. -/
theorem parent_core {R : Venue k → Venue k → Prop} (tot : Complete R)
    (mp : ∀ m, R (inside (mark m)) (inside old)) (pg : R (inside old) (inside orig))
    (bad : ¬ At (fun i j => R (inside i) (inside j)) orig) :
    ∃ v : Role k → Venue k, Copy R false v ∧ v .h = inside old ∧
      ∀ i, i ≠ .h → R (v .h) (v i) := by
  have ct : Complete (fun i j => R (inside i) (inside j)) :=
    fun i j h => tot _ _ (fun e => h (Venue.inside.inj e))
  obtain ⟨pw,gw⟩ := forced ct pg mp bad
  let z (i : Fin 4) : Fin (k+4) := ⟨i.val,by omega⟩
  let tail (j : Fin k) : Fin (k+4) := ⟨j.val+4,by omega⟩
  have ne : (inside (free (z 0)) : Venue k) ≠ inside (free (z 1)) :=
    fun e => Nat.noConfusion (congrArg Fin.val (Cell.free.inj (Venue.inside.inj e)))
  obtain ⟨u,w,huw,ord⟩ : ∃ u w, R (inside (free u)) (inside (free w)) ∧
      ((u = z 0 ∧ w = z 1) ∨ (u = z 1 ∧ w = z 0)) := by
    rcases tot _ _ ne with h | h
    · exact ⟨_,_,h,Or.inl ⟨rfl,rfl⟩⟩
    · exact ⟨_,_,h,Or.inr ⟨rfl,rfl⟩⟩
  let v : Role k → Venue k
    | .h => inside old | .c => inside orig | .p => inside (free u) | .g => inside (free w)
    | .x => inside (free (z 2)) | .y => inside (free (z 3)) | .leaf j => inside (free (tail j))
  have inj : InjectiveOnRoles v := by
    intro i j
    rcases ord with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> cases i <;> cases j <;>
      simp [v,z,tail] <;> try omega
    all_goals
      intro eq
      have ev := congrArg Fin.val eq
      have one : (1 : Fin (k+4)).val = 1 := by
        change 1 % (k+4) = 1
        exact Nat.mod_eq_of_lt (by omega : (1 : Nat) < k+4)
      simp only [one] at ev
      omega
  refine ⟨v,⟨inj,pw _,huw,gw _,⟨gw _,gw _⟩,fun _ => pw _⟩,rfl,?_⟩
  intro i ne; cases i <;> first | exact (ne rfl).elim | exact pg | exact pw _

def thirdSite {k} (j : Fin k) : Mark :=
  if j.val = 0 then a else if j.val = 1 then b else d

theorem three_sources {R : Venue k → Venue k → Prop} (mp : ∀ m, R (inside (mark m)) (inside old))
    (r : Nat) (hr : r ≤ 3) : Supply R (inside old) (firstIn r) (fun j : Fin k => inside (mark (thirdSite j))) := by
  refine ⟨fun j _ => mp _,?_⟩
  intro i j hi hj eq
  have il : i.val < r := by simpa [firstIn] using hi
  have jl : j.val < r := by simpa [firstIn] using hj
  apply Fin.ext
  have me := Cell.mark.inj (Venue.inside.inj eq)
  by_cases iz : i.val = 0 <;> by_cases io : i.val = 1 <;>
    by_cases jz : j.val = 0 <;> by_cases jo : j.val = 1 <;>
    simp [thirdSite,iz,io,jz,jo] at me <;> omega

theorem repair_three {R : Venue k → Venue k → Prop} (tot : Complete R) (asym : Strict R)
    (r : Nat) (hr : r ≤ 3) (flat : Mixed R (firstIn r) true originalFlat) :
    ∃ t : Role k → Venue k, Mixed R (firstIn r) false t := by
  by_cases ok : At (fun i j => R (inside i) (inside j)) orig
  · exact keep_hub flat ok
  have mp (m : Mark) : R (inside (mark m)) (inside old) := by
    cases m with
    | a => exact flat.2.2.2.1
    | b => exact flat.2.2.2.2.1.1
    | d => exact flat.2.2.2.2.1.2
  obtain ⟨v,full,hub,fo⟩ := parent_core tot mp flat.2.2.1 ok
  obtain ⟨t,h,_,_⟩ := insert_incoming asym (firstIn r) v full fo _ (hub.symm ▸ three_sources mp r hr)
  exact ⟨t,h⟩

/-- Flipping any subset of exterior leaves preserves the undirected
adjacency of the flattened caterpillar used in round seven. -/
def flatArcSigned (s : Fin k → Bool) : Role k → Role k → Prop
  | .h, .leaf j => s j = false
  | .leaf j, .h => s j = true
  | i,j => flatArc i j

theorem same_spine (s : Fin k → Bool) (i j : Role k) :
    (flatArcSigned s i j ∨ flatArcSigned s j i) ↔ adjacent i j := by
  cases i <;> cases j <;> first | rfl | simp [flatArcSigned,adjacent,flatArc]

theorem signed_flat_copy_iff (R : A → A → Prop) (s : Fin k → Bool) (v : Role k → A) :
    Mixed R s true v ↔ InjectiveOnRoles v ∧ ∀ i j, flatArcSigned s i j → R (v i) (v j) := by
  constructor
  · rintro ⟨inj,hg,pg,cp,⟨xp,yp⟩,le⟩
    refine ⟨inj,?_⟩
    intro i j e
    cases i <;> cases j <;> simp [flatArcSigned,flatArc] at e <;> first
      | exact hg | exact pg | exact cp | exact xp | exact yp | (rename_i j; simpa [e] using le j)
  · rintro ⟨inj,e⟩
    refine ⟨inj,e _ _ trivial,e _ _ trivial,e _ _ trivial,⟨e _ _ trivial,e _ _ trivial⟩,?_⟩
    intro j; cases he : s j with
    | false => exact e .h (.leaf j) he
    | true => exact e (.leaf j) .h he

theorem in_host {V : Type} (R : V → V → Prop) (tot : Complete R) (asym : Strict R)
    (loc : Venue k → V) (inj : ∀ ⦃i j⦄, loc i = loc j → i = j) (r : Nat) (hr : r ≤ 3)
    (flat : Mixed (fun i j => R (loc i) (loc j)) (firstIn r) true originalFlat) :
    ∃ t : Role k → V, Mixed R (firstIn r) false t := by
  let S (i j : Venue k) := R (loc i) (loc j)
  have ct : Complete S := fun i j ne => tot _ _ (fun e => ne (inj e))
  have anti : Strict S := fun i j => asym (loc i) (loc j)
  have ex := repair_three ct anti r hr flat
  obtain ⟨t,mt⟩ := ex
  exact ⟨fun i => loc (t i),fun {i j} e => mt.1 (inj e),mt.2⟩

namespace Boundary
/-- The previous extremal tournament with the desired exterior leaves
reversed at the original hub. All other arcs remain as in the old example. -/
def arc (s : Fin k → Bool) : Venue k → Venue k → Bool
  | anchor, extra j => !(s j)
  | extra j, anchor => s j
  | i,j => Sharp.arc i j

theorem law (s : Fin k → Bool) (i j : Venue k) :
    arc s i j = true ↔ i ≠ j ∧ arc s j i = false := by
  have oldLaw := Sharp.tournament i j
  cases i <;> cases j <;> first
    | exact oldLaw
    | simp [arc]

theorem flat_present (s : Fin k → Bool) : Mixed (fun i j => arc s i j = true) s true originalFlat := by
  refine ⟨?_,rfl,rfl,rfl,⟨rfl,rfl⟩,?_⟩
  · intro i j e; cases i <;> cases j <;> simp_all [originalFlat]
  · intro j; cases he : s j <;> simp [originalFlat,arc,he]

theorem old_failure (s : Fin k → Bool) :
    ¬ At (fun i j => arc s (inside i) (inside j) = true) orig := Sharp.fixed_fails k

/-- The complete in-neighbourhood of the proposed new hub. -/
theorem incoming_exact (s : Fin k → Bool) (z : Venue k) :
    arc s z (inside orig) = true ↔ z = anchor ∨ z = inside old := by
  cases z with
  | anchor => simp [arc,Sharp.arc]
  | extra j => simp [arc,Sharp.arc]
  | inside i => cases i <;> simp [arc,Sharp.arc,Sharp.cellArc]

theorem third_blocks_pin (k : Nat) :
    ¬ ∃ t : Role (k+3) → Venue (k+3),
      Mixed (fun i j => arc (firstIn 3) i j = true) (firstIn 3) false t ∧ t .h = inside orig := by
  rintro ⟨t,mt,hh⟩
  let j0 : Fin (k+3) := ⟨0,by omega⟩
  let j1 : Fin (k+3) := ⟨1,by omega⟩
  let j2 : Fin (k+3) := ⟨2,by omega⟩
  have pin (j : Fin (k+3)) (e : j.val < 3) : t (.leaf j) = anchor ∨ t (.leaf j) = inside old := by
    apply (incoming_exact (firstIn 3) _).mp
    have edge := mt.2.2.2.2.2 j
    simpa [firstIn,e,hh] using edge
  have nz (i j : Fin (k+3)) (e : i.val ≠ j.val) : t (.leaf i) ≠ t (.leaf j) :=
    fun eq => e (congrArg Fin.val (Role.leaf.inj (mt.1 eq)))
  have h01 := nz j0 j1 (by simp [j0,j1])
  have h02 := nz j0 j2 (by simp [j0,j2])
  have h12 := nz j1 j2 (by simp [j1,j2])
  rcases pin j0 (by simp [j0]) with e | e <;> rcases pin j1 (by simp [j1]) with f | f <;>
    rcases pin j2 (by simp [j2]) with g | g <;> simp_all

theorem incoming_parent (s : Fin k → Bool) (z : Venue k) :
    arc s z (inside old) = true ↔ ∃ m, z = inside (mark m) := by
  cases z with
  | anchor => simp [arc,Sharp.arc]
  | extra j => simp [arc,Sharp.arc]
  | inside i => cases i <;> simp [arc,Sharp.arc,Sharp.cellArc]

set_option maxHeartbeats 500000 in
private theorem four_into_three {V : Type} (v : Fin 4 → V) (a b c : V)
    (all : ∀ i, v i = a ∨ v i = b ∨ v i = c) : ¬ (∀ ⦃i j⦄, v i = v j → i = j) := by
  intro inj
  have ne (i j : Fin 4) (h : i ≠ j) : v i ≠ v j := fun e => h (inj e)
  have h01 := ne 0 1 (by decide)
  have h02 := ne 0 2 (by decide)
  have h03 := ne 0 3 (by decide)
  have h12 := ne 1 2 (by decide)
  have h13 := ne 1 3 (by decide)
  have h23 := ne 2 3 (by decide)
  rcases all 0 with h | h | h <;> rcases all 1 with i | i | i <;>
    rcases all 2 with j | j | j <;> rcases all 3 with z | z | z <;> first
      | exact h01 (h.trans i.symm) | exact h02 (h.trans j.symm) | exact h03 (h.trans z.symm)
      | exact h12 (i.trans j.symm) | exact h13 (i.trans z.symm) | exact h23 (j.trans z.symm)

theorem four_blocks_both (k : Nat) :
    ¬ ∃ t : Role (k+4) → Venue (k+4),
      Mixed (fun i j => arc (firstIn 4) i j = true) (firstIn 4) false t ∧
      (t .h = inside orig ∨ t .h = inside old) := by
  rintro ⟨t,mt,hub⟩
  let embed (i : Fin 4) : Fin (k+4) := ⟨i.val,by omega⟩
  let v (i : Fin 4) := t (.leaf (embed i))
  have inj : ∀ ⦃i j⦄, v i = v j → i = j := by
    intro i j eq
    have he : embed i = embed j := Role.leaf.inj (mt.1 eq)
    exact Fin.ext (congrArg (fun z : Fin (k+4) => z.val) he)
  have src (i : Fin 4) : arc (firstIn 4) (v i) (t .h) = true := by
    have lt : (embed i).val < 4 := i.isLt
    simpa [firstIn,lt,v] using mt.2.2.2.2.2 (embed i)
  rcases hub with hg | hp
  · apply four_into_three v anchor (inside old) anchor _ inj
    intro i
    rcases (incoming_exact _ _).mp (hg ▸ src i) with e | e
    · exact Or.inl e
    · exact Or.inr (Or.inl e)
  · apply four_into_three v (inside (mark a)) (inside (mark b)) (inside (mark d)) _ inj
    intro i
    obtain ⟨m,e⟩ := (incoming_parent _ _).mp (hp ▸ src i)
    cases m <;> simp [e]

#print axioms four_into_three
end Boundary

#print axioms marked_arcs
#print axioms outward_core
#print axioms insert_incoming
#print axioms keep_hub
#print axioms at_new_hub
#print axioms pinned_iff
#print axioms two_sources
#print axioms pinned_two
#print axioms parent_core
#print axioms three_sources
#print axioms repair_three
#print axioms same_spine
#print axioms signed_flat_copy_iff
#print axioms in_host
#print axioms Boundary.law
#print axioms Boundary.flat_present
#print axioms Boundary.old_failure
#print axioms Boundary.incoming_exact
#print axioms Boundary.third_blocks_pin
#print axioms Boundary.incoming_parent
#print axioms Boundary.four_blocks_both
end SumnerLocal.ReverseAttachment.MixedLeaves

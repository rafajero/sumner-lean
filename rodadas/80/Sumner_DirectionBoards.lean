import Sumner_DirectionProfile

namespace SumnerLocal.ThreeArmBounds.Pivot.LeafHall.Exchange.DirectionExamples
open Finset Forced17 MixedBrooms.Attachment.Graft
set_option maxRecDepth 10000
set_option maxHeartbeats 8000000

def Q (v : Fin 32) := v=0 ∨ 9≤v.val
instance (v) : Decidable (Q v) := inferInstanceAs (Decidable (_ ∨ _))
def gap : Gap (Fin 9) (Fin 32) := ⟨start,0⟩
def D (i j : Fin 9) := Forced17.Tree (coreLabel i) (coreLabel j)
instance : DecidableRel D := fun _ _ => inferInstanceAs (Decidable (Forced17.Tree _ _))
def legal (m : Fin 4) (z : Fin 32) := Q z ∧ R m 1 z
instance (m z) : Decidable (legal m z) := inferInstanceAs (Decidable (_ ∧ _))
def site (z : Fin 32) (i : Fin 9) := if i=0 then z else start i
def avail (z v : Fin 32) := v≠z ∧ Q v
instance (z v) : Decidable (avail z v) := inferInstanceAs (Decidable (_ ∧ _))

theorem in_room (z : Fin 32) : z∈gap.room ↔ Q z := by
  rw [Gap.in_room]
  exact (by decide : ∀ v : Fin 32, (∀ i : Fin 9, i≠0 → start i≠v) ↔ Q v) z

theorem legal_iff (m : Fin 4) (z : Fin 32) : gap.CanClose D (R m) z ↔ legal m z := by
  change (_ ∧ (∀ j : Fin 9, j≠0 → D 0 j → R m z (start j)) ∧
    (∀ i : Fin 9, i≠0 → D i 0 → R m (start i) z)) ↔ _
  rw [in_room]
  exact (by decide : ∀ m z, (Q z ∧ (∀ j : Fin 9, j≠0 → D 0 j → R m z (start j)) ∧
    (∀ i : Fin 9, i≠0 → D i 0 → R m (start i) z)) ↔ legal m z) m z

theorem sound (m : Fin 4) : gap.Sound D (R m) := by
  exact (by decide : ∀ m, ∀ i j : Fin 9, i≠0 → j≠0 → D i j → R m (start i) (start j)) m

def sees (m : Fin 4) (z : Fin 32) (i : Fin 8) (v : Fin 32) :=
  avail z v ∧ (if sign i then R m (site z (parent i)) v else R m v (site z (parent i)))
instance (m z i v) : Decidable (sees m z i v) := by unfold sees; infer_instance

def allows (m : Fin 4) (z : Fin 32) (t : Fin 4) (i : Fin 8) (v : Fin 32) :=
  sees m z i v ∧ (t=0 ∨ (parent i≠0 ∧ (t≠2 ∨ ¬R m z v) ∧ (t≠3 ∨ ¬R m v z)))
instance (m z t i v) : Decidable (allows m z t i v) := by unfold allows; infer_instance

noncomputable def rows (m : Fin 4) (z : Fin 32) (t : Fin 4) (i : Fin 8) := univ.filter (allows m z t i)

theorem board_at (m : Fin 4) {z : Fin 32} (hz : z∈gap.room) :
    board (R m) parent sign (gap.close z hz) = rows m z 0 := by
  classical
  funext l
  ext v
  have s : gap.close z hz (parent l)=site z (parent l) := by
    by_cases h : parent l=0
    · change parent l=gap.hole at h
      rw [h,Gap.close_here]
      simp [site,gap]
    · exact (gap.close_there z hz h).trans (by simp [site,h,gap])
  simp only [board,mem_candidates,rows,mem_filter,allows,sees,avail,Gap.free_close,in_room,
    s,true_or,and_true,orient,mem_univ,true_and]

noncomputable def dir (m : Fin 4) (z : Fin 32) (b : Bool) : Finset (Fin 32) :=
  univ.filter (fun v => avail z v ∧ (if b then R m z v else R m v z))

theorem directions_at (m : Fin 4) {z : Fin 32} (hz : z∈gap.room) (b : Bool) :
    candidates (R m) (free (gap.close z hz)) b z=dir m z b := by
  classical
  ext v
  simp only [dir,mem_candidates,mem_filter,mem_univ,true_and,avail,Gap.free_close,in_room,orient]

theorem demands : (MixedParent.group parent sign (0:Fin 9) true).card=2 ∧
    (MixedParent.group parent sign (0:Fin 9) false).card=1 := by
  classical
  have pos : MixedParent.group parent sign (0:Fin 9) true=({0,1}:Finset (Fin 8)) := by
    ext l
    simp only [MixedParent.group,mem_filter,mem_univ,true_and]
    exact (by decide : ∀ l, (parent l=0 ∧ sign l=true) ↔ l∈({0,1}:Finset (Fin 8))) l
  have neg : MixedParent.group parent sign (0:Fin 9) false=({2}:Finset (Fin 8)) := by
    ext l
    simp only [MixedParent.group,mem_filter,mem_univ,true_and]
    exact (by decide : ∀ l, (parent l=0 ∧ sign l=false) ↔ l∈({2}:Finset (Fin 8))) l
  rw [pos,neg]
  decide

theorem residual_rows (m : Fin 4) (z : Fin 32) :
    rows m z 1=MixedParent.other (rows m z 0) parent 0 ∧
    rows m z 2=Blocks.avoid (rows m z 1) (dir m z true) ∧
    rows m z 3=Blocks.avoid (rows m z 1) (dir m z false) := by
  classical
  constructor
  · funext l; ext v
    by_cases h : parent l=0 <;> simp [rows,allows,MixedParent.other,h]
  · constructor <;> funext l <;> ext v <;>
      simp only [rows,mem_filter,allows,Blocks.avoid,mem_sdiff,dir,sees] <;>
      norm_num <;> tauto

private def entry (i : Fin 15) := cases.get! i.val
private def cert (i : Fin 15) (t : Fin 4) := (certificates.get! i.val).get! t.val
private def lhs (c : Cert) (i : Fin c.size) : Fin 8 := ⟨(c.left >>> (3*i.val)) % 8, Nat.mod_lt _ (by decide)⟩
private def rhs (c : Cert) (i : Fin c.size) : Fin 32 := ⟨(c.right >>> (5*i.val)) % 32, Nat.mod_lt _ (by decide)⟩
private noncomputable def bits (n mask : ℕ) := (univ : Finset (Fin n)).filter (fun v => mask.testBit v.val)

private def Valid (m : Fin 4) (z : Fin 32) (t : Fin 4) (c : Cert) : Prop :=
  (∀ i j, lhs c i=lhs c j → i=j) ∧ (∀ i j, rhs c i=rhs c j → i=j) ∧
  (∀ j, allows m z t (lhs c j) (rhs c j)) ∧
  (∀ l v, c.exceptRows.testBit l.val=false → allows m z t l v → c.coverSites.testBit v.val=true) ∧
  (bits 32 c.coverSites).card+(bits 8 c.exceptRows).card=c.size
private noncomputable instance (m z t c) : Decidable (Valid m z t c) := by unfold Valid; infer_instance

private theorem data_valid : ∀ i t, Valid (entry i).1 (entry i).2 t (cert i t) := by decide

private theorem rank_of_cert {m z t c} (h : Valid m z t c) : rank (rows m z t)=c.size := by
  classical
  have low := (matches_iff (rows m z t) c.size).mp
    ⟨⟨lhs c,h.1⟩,⟨rhs c,h.2.1⟩,fun j => mem_filter.mpr ⟨mem_univ _,h.2.2.1 j⟩⟩
  have high := cover_bound (rows m z t) (bits 8 c.exceptRows) (bits 32 c.coverSites) (by
    intro l hl v hv
    have clear : c.exceptRows.testBit l.val=false := by
      by_contra! yes
      exact hl (mem_filter.mpr ⟨mem_univ _,by simpa using yes⟩)
    exact mem_filter.mpr ⟨mem_univ _,h.2.2.2.1 l v clear (mem_filter.mp hv).2⟩)
  exact Nat.le_antisymm (high.trans_eq h.2.2.2.2) low

noncomputable def score (m : Fin 4) (z : Fin 32) : ℕ × ℕ × ℕ × ℕ :=
  (rank (rows m z 0), 3+rank (rows m z 1),
   (dir m z true).card+1+rank (rows m z 2), (dir m z false).card+2+rank (rows m z 3))

noncomputable def values (i : Fin 15) : ℕ × ℕ × ℕ × ℕ :=
  let m := (entry i).1
  let z := (entry i).2
  ((cert i 0).size,3+(cert i 1).size,
    (dir m z true).card+1+(cert i 2).size,(dir m z false).card+2+(cert i 3).size)

theorem score_table (i : Fin 15) : score (entry i).1 (entry i).2 = values i := by
  unfold score values
  simp only [rank_of_cert (data_valid i _)]

theorem find_row (m : Fin 4) (z : Fin 32) :
    legal m z ↔ ∃ i : Fin 15, cases.get! i.val=(m,z) := by
  exact (by decide : ∀ m z, legal m z ↔ ∃ i : Fin 15, cases.get! i.val=(m,z)) m z

end SumnerLocal.ThreeArmBounds.Pivot.LeafHall.Exchange.DirectionExamples

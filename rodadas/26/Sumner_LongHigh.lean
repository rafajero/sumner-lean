import Sumner_LongWindow

namespace SumnerLocal.MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed.SecondSite.Interior.Long
open Finset Graft

private noncomputable def role (d : ℕ) (i : Fin (d+6)) : Slots d :=
  if i.val=0 then side 0 else if i.val=1 then side 2 else
    if h : i.val<d+3 then line ⟨i.val-2,by omega⟩ else triple ⟨i.val-(d+3),by omega⟩
private noncomputable def star (d : ℕ) (i : Fin 4) : Slots d :=
  ([side 1,side 3,side 4,side 5] : List (Slots d)).get i

private noncomputable def number (d : ℕ) : Slots d → ℕ :=
  Sum.elim (fun j => d+3+j.val)
    (Sum.elim (fun j => j.val+2) ([0,d+6,1,d+7,d+8,d+9].get))

private theorem numbered (d : ℕ) (i : Fin (d+6)) : number d (role d i) = i.val := by
  unfold role; split_ifs
  · change 0=i.val; omega
  · change 1=i.val; omega
  · change i.val-2+2=i.val; omega
  · change d+3+(i.val-(d+3))=i.val; omega

private theorem numbered_star (d : ℕ) (i : Fin 4) : number d (star d i) = d+6+i.val := by
  have cases4 : ∀ j : Fin 4, j=0 ∨ j=1 ∨ j=2 ∨ j=3 := by decide
  rcases cases4 i with h|h|h|h <;> rw [h] <;> rfl

private noncomputable def layout (d : ℕ) : (Fin (d+6) ⊕ Fin 4) ↪ Slots d :=
  ⟨Sum.elim (role d) (star d),by
    intro i j h
    have eq := congrArg (number d) h
    cases i <;> cases j <;>
      simp only [Sum.elim_inl,Sum.elim_inr,numbered,numbered_star,Sum.inl.injEq,Sum.inr.injEq] at *
    all_goals first | exact Fin.ext (by omega) | exact False.elim (by omega)⟩

private theorem onLine (d : ℕ) (i : Fin (d+1)) :
    role d (idx d (i.val+2) (by omega)) = line i := by
  have small : i.val+2 < d+3 := by omega
  simp [role,idx,small]
private theorem onFork (d : ℕ) : role d (forkAt d) = triple 0 := by simp [role,forkAt,idx]
private theorem onRoot (d : ℕ) : role d (rootAt d) = triple 1 := by simp [role,rootAt,idx]
private theorem onLeaf (d : ℕ) : role d (leafAt d) = triple 2 := by simp [role,leafAt,idx]

/-- The high-indegree alternative is independent of the distance between the forks. -/
theorem high (d : ℕ) : HighCase (family d) := by
  intro V _ R ht b t bt many room
  obtain ⟨q,tip,bt',xb,sb,chain,pg,pc,yg,ac,bc,cz⟩ := high_slots R ht d bt (by omega) (by omega)
  let f := (layout d).trans q
  have root : f (.inl (rootAt d)) = t := by change q (role d (rootAt d)) = t; rwa [onRoot]
  refine ⟨f,root,pack (family d) f (fits_iff.mpr ?_) ?_ ac bc cz⟩
  · change Walk d R (fun i => q (role d i))
    have g : role d 2 = line 0 := onLine d 0
    have p : role d 0 = side 0 := rfl
    have y : role d 1 = side 2 := rfl
    refine ⟨by simpa only [p,g] using pg,by simpa only [y,g] using yg,?_,by simpa only [onLeaf,onFork] using xb⟩
    intro i
    by_cases lt : i.val < d
    · let j : Fin d := ⟨i.val,lt⟩
      have a := onLine d j.castSucc
      have b' := onLine d j.succ
      change role d (fromAt i) = _ at a
      change role d (toAt i) = _ at b'
      simpa only [a,b'] using chain j
    · by_cases eq : i.val=d
      · have a : fromAt i = idx d ((Fin.last d).val+2) (by omega) := Fin.ext (by change i.val+2=d+2; omega)
        have b' : toAt i = forkAt d := Fin.ext (by change i.val+3=d+3; omega)
        simpa only [a,b',onLine,onFork] using sb
      · have a : fromAt i = forkAt d := Fin.ext (by change i.val+2=d+3; omega)
        have b' : toAt i = rootAt d := Fin.ext (by change i.val+3=d+4; omega)
        simpa only [a,b',onFork,onRoot] using bt'
  · exact pc

end SumnerLocal.MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed.SecondSite.Interior.Long

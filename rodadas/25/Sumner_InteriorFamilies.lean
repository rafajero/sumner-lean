import Sumner_WindowPrefix
import Sumner_WindowBounds
import Sumner_InteriorHigh
import Sumner_InteriorEight
import Sumner_InteriorNine

namespace SumnerLocal.MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed.SecondSite.Interior
open Finset Graft Tail

noncomputable def eight : Window 5 := ⟨[(0,2),(1,2),(2,3),(3,4),(4,5),(5,6),(7,5)],6,by decide⟩

private theorem fitsEight {V : Type} {R : V → V → Prop} {e : Fin 8 → V}
    (h : patternEight R e) : Fits eight R e := by
  obtain ⟨pg,yg,h0,h1,h2,h3,h4⟩ := h
  intro i j edge
  simp only [eight,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at edge
  rcases edge with a|a|a|a|a|a|a <;> obtain ⟨rfl,rfl⟩ := a <;> assumption

theorem anchorEight : Anchored eight := by
  intro V R ht e path best
  have order : List.ofFn e = ([0,1,2,3,4,5,6,7] : List (Fin 8)).map e := rfl
  obtain ⟨f,tip,sk⟩ := lastEight R ht e path (order ▸ best)
  by_cases yp : R (e (f 1)) (e (f 0))
  · exact ⟨f,tip,fitsEight sk,yp⟩
  · let swap : Fin 8 ↪ Fin 8 := ⟨[1,0,2,3,4,5,6,7].get,by decide⟩
    obtain ⟨pg,yg,h0,h1,h2,h3,h4⟩ := sk
    refine ⟨swap.trans f,tip,fitsEight ⟨yg,pg,h0,h1,h2,h3,h4⟩,?_⟩
    exact (ht _ _).mpr ⟨fun eq => (by decide : (0 : Fin 8) ≠ 1) (f.injective (e.injective eq)),yp⟩

private noncomputable def layoutEight : (Fin 8 ⊕ Fin 4) ↪ Slots 2 :=
  ⟨Sum.elim ([side 0,side 2,line 0,line 1,line 2,triple 0,triple 1,triple 2].get) ([side 1,side 3,side 4,side 5].get),by decide⟩

theorem highEight : HighCase eight := by
  intro V _ R ht b t bt many room
  obtain ⟨q,tip,bt',xb,sb,chain,pg,pc,yg,ac,bc,cz⟩ := high_slots R ht 2 bt many (by omega)
  let f := layoutEight.trans q
  exact ⟨f,tip,pack eight f (fitsEight ⟨pg,yg,chain 0,chain 1,sb,bt',xb⟩) pc ac bc cz⟩

theorem upstreamEight : Upstream eight := by
  intro a h i
  have h0 := h 0 2 (by decide)
  have h1 := h 1 2 (by decide)
  have h2 := h 2 3 (by decide)
  have h3 := h 3 4 (by decide)
  have h4 := h 4 5 (by decide)
  have h5 := h 5 6 (by decide)
  have h6 := h 7 5 (by decide)
  change a i ≤ a 6
  have casesN : ∀ j : Fin 8, j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 ∨ j=7 := by decide
  rcases casesN i with e|e|e|e|e|e|e|e <;> rw [e] <;> omega

theorem exactEight (r m N : ℕ) (room : 2*r+18 ≤ N) :
    Guaranteed (Copy (grow (branch eight) r)) m N ↔ r+8 ≤ m :=
  exact_marks eight (extend_prefix eight anchorEight) highEight upstreamEight r m N room

theorem familyEight {V : Type} [Fintype V] (R : V → V → Prop) (ht : Tournament R)
    (r : ℕ) (room : 2*r+27 ≤ Fintype.card V) :
    HubCopy R true (tree eight r 1 1) 4 0 :=
  one_out eight (extend_prefix eight anchorEight) highEight (by decide) R ht r 1
    (by omega) (by omega)

noncomputable def nine : Window 6 := ⟨[(0,2),(1,2),(2,3),(3,4),(4,5),(5,6),(6,7),(8,6)],7,by decide⟩

private theorem fitsNine {V : Type} {R : V → V → Prop} {e : Fin 9 → V}
    (h : patternNine R e) : Fits nine R e := by
  obtain ⟨pg,yg,h0,h1,h2,h3,h4,h5⟩ := h
  intro i j edge
  simp only [nine,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at edge
  rcases edge with a|a|a|a|a|a|a|a <;> obtain ⟨rfl,rfl⟩ := a <;> assumption

theorem anchorNine : Anchored nine := by
  intro V R ht e path best
  have order : List.ofFn e = ([0,1,2,3,4,5,6,7,8] : List (Fin 9)).map e := rfl
  obtain ⟨f,tip,sk⟩ := lastNine R ht e path (order ▸ best)
  by_cases yp : R (e (f 1)) (e (f 0))
  · exact ⟨f,tip,fitsNine sk,yp⟩
  · let swap : Fin 9 ↪ Fin 9 := ⟨[1,0,2,3,4,5,6,7,8].get,by decide⟩
    obtain ⟨pg,yg,h0,h1,h2,h3,h4,h5⟩ := sk
    refine ⟨swap.trans f,tip,fitsNine ⟨yg,pg,h0,h1,h2,h3,h4,h5⟩,?_⟩
    exact (ht _ _).mpr ⟨fun eq => (by decide : (0 : Fin 9) ≠ 1) (f.injective (e.injective eq)),yp⟩

private noncomputable def layoutNine : (Fin 9 ⊕ Fin 4) ↪ Slots 3 :=
  ⟨Sum.elim ([side 0,side 2,line 0,line 1,line 2,line 3,triple 0,triple 1,triple 2].get) ([side 1,side 3,side 4,side 5].get),by decide⟩

theorem highNine : HighCase nine := by
  intro V _ R ht b t bt many room
  obtain ⟨q,tip,bt',xb,sb,chain,pg,pc,yg,ac,bc,cz⟩ := high_slots R ht 3 bt many (by omega)
  let f := layoutNine.trans q
  exact ⟨f,tip,pack nine f (fitsNine ⟨pg,yg,chain 0,chain 1,chain 2,sb,bt',xb⟩) pc ac bc cz⟩

theorem upstreamNine : Upstream nine := by
  intro a h i
  have h0 := h 0 2 (by decide)
  have h1 := h 1 2 (by decide)
  have h2 := h 2 3 (by decide)
  have h3 := h 3 4 (by decide)
  have h4 := h 4 5 (by decide)
  have h5 := h 5 6 (by decide)
  have h6 := h 6 7 (by decide)
  have h7 := h 8 6 (by decide)
  change a i ≤ a 7
  have casesN : ∀ j : Fin 9, j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 ∨ j=7 ∨ j=8 := by decide
  rcases casesN i with e|e|e|e|e|e|e|e|e <;> rw [e] <;> omega

theorem exactNine (r m N : ℕ) (room : 2*r+20 ≤ N) :
    Guaranteed (Copy (grow (branch nine) r)) m N ↔ r+9 ≤ m :=
  exact_marks nine (extend_prefix nine anchorNine) highNine upstreamNine r m N room

theorem familyNine {V : Type} [Fintype V] (R : V → V → Prop) (ht : Tournament R)
    (r : ℕ) (room : 2*r+29 ≤ Fintype.card V) :
    HubCopy R true (tree nine r 1 1) 4 0 :=
  one_out nine (extend_prefix nine anchorNine) highNine (by decide) R ht r 1
    (by omega) (by omega)

end SumnerLocal.MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed.SecondSite.Interior

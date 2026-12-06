import Sumner_SpineCertificates87
import Sumner_TwoPivotCriterion
import Sumner_TripleReserve87

namespace SumnerLocal.ThreeArmBounds.Pivot.Round87.SpineFamily
open Finset MixedBrooms SinkExtension LeafTransfer Attachment.Graft SpineData
open MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

/-- Reverse exactly the first spine edge in the round-84 reference tree.
All old core vertices retain their labels from the fourteen-vertex template. -/
theorem first_reversal : ∀ i j : Fin 14, edge g196 i j ↔
    (i=0 ∧ j=1) ∨ (edge Round84.fixed i j ∧ (i,j)≠(1,0)) := by decide

abbrev Nodes (r s : ℕ) := (Fin 14 ⊕ Fin (r+1)) ⊕ Fin (s+2)
abbrev whole (r s : ℕ) := LeafTransfer.Add (LeafTransfer.Add (edge g196) (0 : Fin 14) false (r+1))
    (.inl (8 : Fin 14)) true (s+2)

/-- The two leaf blocks have exactly the same incidences as in round 84. -/
def oldLabel {r s : ℕ} : Nodes r s → Round84.Nodes r s
  | .inl (.inl i) => .inl i
  | .inl (.inr i) => .inr (.inl i)
  | .inr i => .inr (.inr i)

theorem labelled_reversal (r s : ℕ) (x y : Nodes r s) : whole r s x y ↔
    (x=.inl (.inl 0) ∧ y=.inl (.inl 1)) ∨
      (Round84.whole r s (oldLabel x) (oldLabel y) ∧ ¬(x=.inl (.inl 1) ∧ y=.inl (.inl 0))) := by
  rcases x with (i|i)|i <;> rcases y with (j|j)|j
  · simpa [whole,LeafTransfer.Add,oldLabel,Round84.whole,Prod.ext_iff] using first_reversal i j
  all_goals simp [whole,LeafTransfer.Add,oldLabel,Round84.whole]

theorem order (r s : ℕ) : Fintype.card (Nodes r s)=17+r+s := by
  simp only [Nodes,Fintype.card_sum,Fintype.card_fin]; omega

private instance {n : ℕ} (F : Edges n) (b : Bool) : DecidableRel (Model (edge F) b) := by
  rintro (_|i) (_|j) <;> unfold Model <;> infer_instance

private instance {n : ℕ} (F : Edges n) (p : Fin n) (b : Bool) (k : ℕ) :
    DecidableRel (LeafTransfer.Add (edge F) p b k) := by
  rintro (i|i) (j|j) <;> unfold LeafTransfer.Add <;> infer_instance

private def cutP : Cut (edge g196) (0 : Fin 14) false (edge g197) :=
  ⟨⟨([none, some 0, some 1, some 2, some 3, some 4, some 5, some 6, some 7, some 8, some 9, some 10, some 11, some 12] : List (Option (Fin 13))).get,by decide⟩,rfl,by decide⟩

private noncomputable def cutPSites : Finset (Fin 14) := {0, 1, 9, 10}
private theorem cutPCard : cutPSites.card=4 := by decide

private theorem cutPSafe : ∀ j∈cutPSites, j=0 ∨ orient (edge g196) (!false) 0 j := by
  change ∀ j∈cutPSites, j=0 ∨ edge g196 0 j; decide

private def cutQ : Cut (edge g196) (8 : Fin 14) true (edge g208) :=
  ⟨⟨([some 0, some 1, some 2, some 3, some 4, some 5, some 6, some 7, none, some 8, some 9, some 10, some 11, some 12] : List (Option (Fin 13))).get,by decide⟩,rfl,by decide⟩

private noncomputable def cutQSites : Finset (Fin 14) := {7, 8, 13}
private theorem cutQCard : cutQSites.card=3 := by decide

private theorem cutQSafe : ∀ j∈cutQSites, j=8 ∨ orient (edge g196) (!true) 8 j := by
  change ∀ j∈cutQSites, j=8 ∨ edge g196 j 8; decide

private def cutHP : Cut (edge g208) (0 : Fin 13) false (edge g211) :=
  ⟨⟨([none, some 0, some 1, some 2, some 3, some 4, some 5, some 6, some 7, some 8, some 9, some 10, some 11] : List (Option (Fin 12))).get,by decide⟩,rfl,by decide⟩

private noncomputable def cutHPSites : Finset (Fin 13) := {0, 1, 8, 9}
private theorem cutHPCard : cutHPSites.card=4 := by decide

private theorem cutHPSafe : ∀ j∈cutHPSites, j=0 ∨ orient (edge g208) (!false) 0 j := by
  change ∀ j∈cutHPSites, j=0 ∨ edge g208 0 j; decide

private def cutFQ : Cut (edge g197) (7 : Fin 13) true (edge g211) :=
  ⟨⟨([some 0, some 1, some 2, some 3, some 4, some 5, some 6, none, some 7, some 8, some 9, some 10, some 11] : List (Option (Fin 12))).get,by decide⟩,rfl,by decide⟩

private noncomputable def cutFQSites : Finset (Fin 13) := {6, 7, 12}
private theorem cutFQCard : cutFQSites.card=3 := by decide

private theorem cutFQSafe : ∀ j∈cutFQSites, j=7 ∨ orient (edge g197) (!true) 7 j := by
  change ∀ j∈cutFQSites, j=7 ∨ edge g197 j 7; decide

private theorem p_after1 : Universal (LeafTransfer.Add (edge g208) (0 : Fin 13) false 1) 18 := by
  let label : Fin 13 ⊕ Fin 1 → Fin 14 := Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get ([13]).get
  intro V _ R ht size
  exact ForestBudget.transport (E:=edge g213) ⟨label,by decide⟩ (by decide) (by exact @boundg213) R ht size

private theorem p_after2 : Universal (LeafTransfer.Add (edge g208) (0 : Fin 13) false 2) 20 := by
  let label : Fin 13 ⊕ Fin 2 → Fin 15 := Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get ([13, 14]).get
  intro V _ R ht size
  exact ForestBudget.transport (E:=edge g222) ⟨label,by decide⟩ (by decide) (by exact @boundg222) R ht size

private theorem q_after2 : Universal (LeafTransfer.Add (edge g197) (7 : Fin 13) true 2) 18 := by
  let label : Fin 13 ⊕ Fin 2 → Fin 15 := Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get ([13, 14]).get
  intro V _ R ht size
  exact ForestBudget.transport (E:=edge g229) ⟨label,by decide⟩ (by decide) (by exact @boundg229) R ht size

private theorem q_after3 : Universal (LeafTransfer.Add (edge g197) (7 : Fin 13) true 3) 18 := by
  let label : Fin 13 ⊕ Fin 3 → Fin 16 := Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get ([13, 14, 15]).get
  intro V _ R ht size
  exact ForestBudget.transport (E:=edge g236) ⟨label,by decide⟩ (by decide) (by exact @boundg236) R ht size

private theorem q_after4 : Universal (LeafTransfer.Add (edge g197) (7 : Fin 13) true 4) 19 := by
  let label : Fin 13 ⊕ Fin 4 → Fin 17 := Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get ([13, 14, 15, 16]).get
  intro V _ R ht size
  exact ForestBudget.transport (E:=edge g238) ⟨label,by decide⟩ (by decide) (by exact @boundg238) R ht size

private theorem q_after5 : Universal (LeafTransfer.Add (edge g197) (7 : Fin 13) true 5) 21 := by
  let label : Fin 13 ⊕ Fin 5 → Fin 18 := Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get ([13, 14, 15, 16, 17]).get
  intro V _ R ht size
  exact ForestBudget.transport (E:=edge g243) ⟨label,by decide⟩ (by decide) (by exact @boundg243) R ht size

private theorem q_after6 : Universal (LeafTransfer.Add (edge g197) (7 : Fin 13) true 6) 23 := by
  let label : Fin 13 ⊕ Fin 6 → Fin 19 := Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get ([13, 14, 15, 16, 17, 18]).get
  intro V _ R ht size
  exact ForestBudget.transport (E:=edge g248) ⟨label,by decide⟩ (by decide) (by exact @boundg248) R ht size

private theorem q_after7 : Universal (LeafTransfer.Add (edge g197) (7 : Fin 13) true 7) 26 := by
  let label : Fin 13 ⊕ Fin 7 → Fin 20 := Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get ([13, 14, 15, 16, 17, 18, 19]).get
  intro V _ R ht size
  exact ForestBudget.transport (E:=edge g254) ⟨label,by decide⟩ (by decide) (by exact @boundg254) R ht size

private theorem q_after8 : Universal (LeafTransfer.Add (edge g197) (7 : Fin 13) true 8) 28 := by
  let label : Fin 13 ⊕ Fin 8 → Fin 21 := Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get ([13, 14, 15, 16, 17, 18, 19, 20]).get
  intro V _ R ht size
  exact ForestBudget.transport (E:=edge g260) ⟨label,by decide⟩ (by decide) (by exact @boundg260) R ht size

private theorem q_axis2 : Universal (LeafTransfer.Add (edge g196) (8 : Fin 14) true 2) 25 := by
  let label : Fin 14 ⊕ Fin 2 → Fin 16 := Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13]).get ([14, 15]).get
  intro V _ R ht size
  exact ForestBudget.transport (E:=edge g266) ⟨label,by decide⟩ (by decide) (by exact @boundg266) R ht size

private theorem axisP (a : ℕ) : Universal (LeafTransfer.Add (edge g196) (0 : Fin 14) false a) (25+2*a) := by
  intro V _ R ht size
  apply transfer cutP (by exact @boundg196) (by exact @boundg197) cutPSites cutPSafe a _ (by omega) _ R ht size
  rw [Fintype.card_fin,cutPCard]; omega

private theorem axisQ (b : ℕ) (minb : 2≤b) : Universal (LeafTransfer.Add (edge g196) (8 : Fin 14) true b) (26+2*b) := by
  intro V _ R ht size
  by_cases eq : b=2
  · subst b; exact q_axis2 R ht (by omega)
  · apply transfer cutQ (by exact @boundg196) (by exact @boundg208) cutQSites cutQSafe b _ (by omega) _ R ht size
    rw [Fintype.card_fin,cutQCard]; omega

private theorem forestP (a : ℕ) (mina : 1≤a) : Universal (LeafTransfer.Add (edge g208) (0 : Fin 13) false a) (18+2*a) := by
  intro V _ R ht size
  by_cases few : a≤2
  · obtain h|h : a=1 ∨ a=2 := by omega
    · subst a; exact p_after1 R ht (by omega)
    · subst a; exact p_after2 R ht (by omega)
  · apply transfer cutHP (by exact @boundg208) (by exact @boundg211) cutHPSites cutHPSafe a _ (by omega) _ R ht size
    rw [Fintype.card_fin,cutHPCard]; omega

private theorem forestQ (b : ℕ) (minb : 2≤b) :
    Universal (LeafTransfer.Add (edge g197) (7 : Fin 13) true b) (max (13+2*b) (16+b)) := by
  intro V _ R ht size
  by_cases few : b≤8
  · obtain h|h|h|h|h|h|h : b=2 ∨ b=3 ∨ b=4 ∨ b=5 ∨ b=6 ∨ b=7 ∨ b=8 := by omega
    · subst b; exact q_after2 R ht (by omega)
    · subst b; exact q_after3 R ht (by omega)
    · subst b; exact q_after4 R ht (by omega)
    · subst b; exact q_after5 R ht (by omega)
    · subst b; exact q_after6 R ht (by omega)
    · subst b; exact q_after7 R ht (by omega)
    · subst b; exact q_after8 R ht (by omega)
  · apply transfer cutFQ (by exact @boundg197) (by exact @boundg211) cutFQSites cutFQSafe b _ (by omega) _ R ht size
    rw [Fintype.card_fin,cutFQCard]; omega

/-- Choose the last pivot after seeing both independent multiplicities. -/
private theorem bound_at (a b M : ℕ) (mina : 1≤a) (minb : 2≤b)
    (choice : (25+2*a+2*b≤M ∧ 18+2*a+b+(14+a-3)≤M) ∨
      (26+2*b+2*a≤M ∧ max (13+2*b) (16+b)+a+(14+b-4)≤M)) :
    Universal (LeafTransfer.Add (LeafTransfer.Add (edge g196) (0 : Fin 14) false a) (.inl (8 : Fin 14)) true b) M := by
  apply two_pivots cutP cutQ (7 : Fin 13) (0 : Fin 13) rfl rfl cutPSites cutQSites cutPSafe cutQSafe a b M
    (25+2*a) (26+2*b) (max (13+2*b) (16+b)) (18+2*a)
    (by exact @axisP a) (by exact @axisQ b minb) (by exact @forestQ b minb) (by exact @forestP a mina)
  simpa only [Fintype.card_fin,cutPCard,cutQCard] using choice

/-- Sumner's bound for all independent numbers of extra incoming and outgoing leaves. -/
theorem independent (r s : ℕ) : Universal (whole r s) (2*(17+r+s)-2) := by
  apply bound_at <;> omega

/-- A further vertex is saved whenever the outgoing side is sufficiently large. -/
theorem one_more (r s : ℕ) (more : r+3≤s) : Universal (whole r s) (2*(17+r+s)-3) := by
  apply bound_at (r+1) (s+2) _ (by omega) (by omega)
  left; constructor <;> omega

/-- In the tree with s+1 extra outgoing leaves, pruning one of those leaves
leaves a copy avoiding any three prescribed tournament vertices. -/
theorem pruned_three_reservations (r s : ℕ) (more : r+3≤s) {V : Type} [Fintype V]
    {R : V → V → Prop} (tour : Tournament R) (room : 2*(17+r+(s+1))-2≤Fintype.card V)
    (A : Finset V) (three : A.card≤3) : Avoids (whole r s) R (.inl (.inl 8)) A :=
  avoid_set_of_bound tour _ A (by exact @one_more r s more) (by omega)

/-- Labels 0–16 are the original tree, 17–19 enter vertex 0, and 20–22 leave vertex 8. -/
def reference23 : Edges 23 := [(1,0), (2,1), (2,3), (3,4), (5,4), (6,5), (6,7), (7,8), (0,9), (0,10), (11,0), (12,2), (13,6), (8,14), (8,15), (16,8), (17,0), (18,0), (19,0), (8,20), (8,21), (8,22)]

def reversedEdge : Fin 7 → Fin 23 × Fin 23 := ([(1,0), (2,1), (2,3), (5,4), (6,5), (6,7), (7,8)]).get

def catalogue : Fin 7 → Edges 23 := ([g0, g32, g55, g87, g137, g162, g186]).get

def thresholds : Fin 7 → ℕ := ([36, 38, 36, 36, 36, 37, 39]).get

theorem exactly_one_reversal : ∀ k i j, edge (catalogue k) i j ↔
    (i,j)=((reversedEdge k).2,(reversedEdge k).1) ∨
    (edge reference23 i j ∧ (i,j)≠reversedEdge k) := by decide

theorem seven_certificates (k : Fin 7) : Universal (edge (catalogue k)) (thresholds k) := by
  fin_cases k
  · exact @flip0_bound
  · exact @flip1_bound
  · exact @flip2_bound
  · exact @flip4_bound
  · exact @flip5_bound
  · exact @flip6_bound
  · exact @flip7_bound

end SumnerLocal.ThreeArmBounds.Pivot.Round87.SpineFamily

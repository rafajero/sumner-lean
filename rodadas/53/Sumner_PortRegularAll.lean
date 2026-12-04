import Sumner_PortBatch
import Sumner_PortMarkedLeaves

namespace SumnerLocal.ThreeArmBounds.Pivot.PortBatch
open MixedBrooms SinkExtension AdaptiveReserve
open MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed

set_option maxHeartbeats 3500000
set_option maxRecDepth 20000

def Regular (z : PortOrder.Entry) : Prop :=
  ∀ (R : Fin 30 → Fin 30 → Prop),Tournament R → ∀ x y,R x y →
    (nb R x).card=15 → (nb R y).card=14 → Deferred.Semidegree R 14 →
    ∃ f : Fin 16 ↪ Fin 30,f z.left=x ∧ f z.right=y ∧ ∀ u v,edge z.tree u v → R (f u) (f v)

def core013945478 : Edges 14 := [(2,1), (2,3), (4,3), (4,5), (4,6), (4,7), (8,3), (8,9), (0,1), (0,10), (11,10), (11,12), (13,10)]

noncomputable def root013945478 : Rooting (edge core013945478) :=
  ⟨0,([0, 0, 1, 2, 3, 4, 4, 4, 3, 8, 0, 10, 11, 10]).get,([0, 1, 2, 3, 4, 5, 5, 5, 4, 5, 1, 2, 3, 2]).get,
    rfl,by decide,by decide,by decide⟩

noncomputable def labels013945478 : Fin 16 → TwoParents.Nodes (Fin 14) 1 1 :=
  ([.inl 1, .inl 2, .inl 3, .inl 4, .inr (.inl 0), .inl 5, .inl 6, .inl 7, .inl 8, .inr (.inr 0), .inl 9, .inl 0, .inl 10, .inl 11, .inl 12, .inl 13]).get

theorem semidegree013945478 {V : Type} [Fintype V] (R : V → V → Prop) (ht : Tournament R) (x y : V)
    (xy : R x y) (deg : Deferred.Semidegree R 14) :
    ∃ f : Fin 16 ↪ V,f 11=x ∧ f 0=y ∧ ∀ i j,edge entry013945478.tree i j → R (f i) (f j) :=
  PortOrder.labelled_leaves (edge entry013945478.tree) (edge core013945478) root013945478 1 4 8 true
    (by decide) (by decide) (by decide) (by decide) ⟨labels013945478,by decide⟩ (by decide)
    11 0 rfl rfl R ht x y xy (by simpa using deg)

theorem regular013945478 : Regular entry013945478 := by
  intro R ht x y xy _ _ deg
  exact semidegree013945478 R ht x y xy deg

def core013956359 : Edges 14 := [(0,2), (0,1), (3,2), (3,4), (3,8), (5,4), (6,4), (7,4), (9,8), (10,1), (10,11), (10,12), (13,1)]

noncomputable def root013956359 : Rooting (edge core013956359) :=
  ⟨0,([0, 0, 0, 2, 3, 4, 4, 4, 3, 8, 1, 10, 10, 1]).get,([0, 1, 1, 2, 3, 4, 4, 4, 3, 4, 2, 3, 3, 2]).get,
    rfl,by decide,by decide,by decide⟩

noncomputable def labels013956359 : Fin 16 → TwoParents.Nodes (Fin 14) 1 1 :=
  ([.inl 0, .inl 2, .inl 3, .inl 4, .inr (.inl 0), .inl 5, .inl 6, .inl 7, .inl 8, .inr (.inr 0), .inl 9, .inl 1, .inl 10, .inl 11, .inl 12, .inl 13]).get

theorem semidegree013956359 {V : Type} [Fintype V] (R : V → V → Prop) (ht : Tournament R) (x y : V)
    (xy : R x y) (deg : Deferred.Semidegree R 14) :
    ∃ f : Fin 16 ↪ V,f 0=x ∧ f 11=y ∧ ∀ i j,edge entry013956359.tree i j → R (f i) (f j) :=
  PortOrder.labelled_leaves (edge entry013956359.tree) (edge core013956359) root013956359 1 4 8 false
    (by decide) (by decide) (by decide) (by decide) ⟨labels013956359,by decide⟩ (by decide)
    0 11 rfl rfl R ht x y xy (by simpa using deg)

theorem regular013956359 : Regular entry013956359 := by
  intro R ht x y xy _ _ deg
  exact semidegree013956359 R ht x y xy deg

def core016043136 : Edges 14 := [(3,2), (3,1), (0,1), (0,4), (0,5), (0,6), (7,2), (7,8), (7,11), (8,9), (10,9), (12,11), (13,11)]

noncomputable def root016043136 : Rooting (edge core016043136) :=
  ⟨0,([0, 0, 3, 1, 0, 0, 0, 2, 7, 8, 9, 7, 11, 11]).get,([0, 1, 3, 2, 1, 1, 1, 4, 5, 6, 7, 5, 6, 6]).get,
    rfl,by decide,by decide,by decide⟩

noncomputable def labels016043136 : Fin 16 → TwoParents.Nodes (Fin 14) 1 1 :=
  ([.inl 2, .inl 3, .inl 1, .inl 0, .inl 4, .inl 5, .inl 6, .inr (.inl 0), .inl 7, .inl 8, .inl 9, .inr (.inr 0), .inl 10, .inl 11, .inl 12, .inl 13]).get

theorem semidegree016043136 {V : Type} [Fintype V] (R : V → V → Prop) (ht : Tournament R) (x y : V)
    (xy : R x y) (deg : Deferred.Semidegree R 14) :
    ∃ f : Fin 16 ↪ V,f 3=x ∧ f 2=y ∧ ∀ i j,edge entry016043136.tree i j → R (f i) (f j) :=
  PortOrder.labelled_leaves (edge entry016043136.tree) (edge core016043136) root016043136 1 1 9 false
    (by decide) (by decide) (by decide) (by decide) ⟨labels016043136,by decide⟩ (by decide)
    3 2 rfl rfl R ht x y xy (by simpa using deg)

theorem regular016043136 : Regular entry016043136 := by
  intro R ht x y xy _ _ deg
  exact semidegree016043136 R ht x y xy deg

def core016043139 : Edges 14 := [(3,2), (3,1), (0,1), (0,4), (0,5), (6,1), (7,2), (7,8), (7,11), (9,8), (9,10), (12,11), (13,11)]

noncomputable def root016043139 : Rooting (edge core016043139) :=
  ⟨0,([0, 0, 3, 1, 0, 0, 1, 2, 7, 8, 9, 7, 11, 11]).get,([0, 1, 3, 2, 1, 1, 2, 4, 5, 6, 7, 5, 6, 6]).get,
    rfl,by decide,by decide,by decide⟩

noncomputable def labels016043139 : Fin 16 → TwoParents.Nodes (Fin 14) 1 1 :=
  ([.inl 2, .inl 3, .inl 1, .inl 0, .inr (.inl 0), .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inr (.inr 0), .inl 10, .inl 11, .inl 12, .inl 13]).get

theorem semidegree016043139 {V : Type} [Fintype V] (R : V → V → Prop) (ht : Tournament R) (x y : V)
    (xy : R x y) (deg : Deferred.Semidegree R 14) :
    ∃ f : Fin 16 ↪ V,f 3=x ∧ f 2=y ∧ ∀ i j,edge entry016043139.tree i j → R (f i) (f j) :=
  PortOrder.labelled_leaves (edge entry016043139.tree) (edge core016043139) root016043139 1 0 9 true
    (by decide) (by decide) (by decide) (by decide) ⟨labels016043139,by decide⟩ (by decide)
    3 2 rfl rfl R ht x y xy (by simpa using deg)

theorem regular016043139 : Regular entry016043139 := by
  intro R ht x y xy _ _ deg
  exact semidegree016043139 R ht x y xy deg

theorem regular025938378 : Regular entry025938378 := by
  intro R ht x y xy dx dy _
  exact marked025938378 R ht x y xy dx dy

def core028385210 : Edges 14 := [(0,1), (0,6), (2,1), (2,3), (2,4), (2,5), (6,12), (7,6), (7,8), (7,9), (7,10), (11,7), (13,0)]

noncomputable def root028385210 : Rooting (edge core028385210) :=
  ⟨0,([0, 0, 1, 2, 2, 2, 0, 6, 7, 7, 7, 7, 6, 0]).get,([0, 1, 2, 3, 3, 3, 1, 2, 3, 3, 3, 3, 2, 1]).get,
    rfl,by decide,by decide,by decide⟩

noncomputable def labels028385210 : Fin 16 → TwoParents.Nodes (Fin 14) 1 1 :=
  ([.inl 0, .inl 1, .inl 2, .inr (.inr 0), .inl 3, .inl 4, .inl 5, .inr (.inl 0), .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get

theorem semidegree028385210 {V : Type} [Fintype V] (R : V → V → Prop) (ht : Tournament R) (x y : V)
    (xy : R x y) (deg : Deferred.Semidegree R 14) :
    ∃ f : Fin 16 ↪ V,f 0=x ∧ f 1=y ∧ ∀ i j,edge entry028385210.tree i j → R (f i) (f j) :=
  PortOrder.labelled_leaves (edge entry028385210.tree) (edge core028385210) root028385210 1 1 2 true
    (by decide) (by decide) (by decide) (by decide) ⟨labels028385210,by decide⟩ (by decide)
    0 1 rfl rfl R ht x y xy (by simpa using deg)

theorem regular028385210 : Regular entry028385210 := by
  intro R ht x y xy _ _ deg
  exact semidegree028385210 R ht x y xy deg

def core028385211 : Edges 14 := [(0,1), (0,6), (2,1), (2,3), (2,4), (2,5), (6,12), (7,6), (7,8), (7,9), (10,7), (11,7), (13,0)]

noncomputable def root028385211 : Rooting (edge core028385211) :=
  ⟨0,([0, 0, 1, 2, 2, 2, 0, 6, 7, 7, 7, 7, 6, 0]).get,([0, 1, 2, 3, 3, 3, 1, 2, 3, 3, 3, 3, 2, 1]).get,
    rfl,by decide,by decide,by decide⟩

noncomputable def labels028385211 : Fin 16 → TwoParents.Nodes (Fin 14) 1 1 :=
  ([.inl 0, .inl 1, .inl 2, .inr (.inr 0), .inl 3, .inl 4, .inl 5, .inr (.inl 0), .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get

theorem semidegree028385211 {V : Type} [Fintype V] (R : V → V → Prop) (ht : Tournament R) (x y : V)
    (xy : R x y) (deg : Deferred.Semidegree R 14) :
    ∃ f : Fin 16 ↪ V,f 0=x ∧ f 1=y ∧ ∀ i j,edge entry028385211.tree i j → R (f i) (f j) :=
  PortOrder.labelled_leaves (edge entry028385211.tree) (edge core028385211) root028385211 1 1 2 true
    (by decide) (by decide) (by decide) (by decide) ⟨labels028385211,by decide⟩ (by decide)
    0 1 rfl rfl R ht x y xy (by simpa using deg)

theorem regular028385211 : Regular entry028385211 := by
  intro R ht x y xy _ _ deg
  exact semidegree028385211 R ht x y xy deg

theorem regular028385212 : Regular entry028385212 := by
  intro R ht x y xy dx dy _
  exact marked028385212 R ht x y xy dx dy

theorem regular028385219 : Regular entry028385219 := by
  intro R ht x y xy dx dy _
  exact PortPilot.marked R ht x y xy dx dy

theorem regular028385220 : Regular entry028385220 := by
  intro R ht x y xy dx dy _
  exact marked028385220 R ht x y xy dx dy

theorem regular028385221 : Regular entry028385221 := by
  intro R ht x y xy dx dy _
  exact marked028385221 R ht x y xy dx dy

theorem regular028385228 : Regular entry028385228 := by
  intro R ht x y xy dx dy _
  exact marked028385228 R ht x y xy dx dy

theorem regular028385229 : Regular entry028385229 := by
  intro R ht x y xy dx dy _
  exact marked028385229 R ht x y xy dx dy

theorem regular028385236 : Regular entry028385236 := by
  intro R ht x y xy dx dy _
  exact marked028385236 R ht x y xy dx dy

theorem regular028387620 : Regular entry028387620 := by
  intro R ht x y xy dx dy _
  exact marked028387620 R ht x y xy dx dy

theorem regular028387621 : Regular entry028387621 := by
  intro R ht x y xy dx dy _
  exact marked028387621 R ht x y xy dx dy

theorem regular028387622 : Regular entry028387622 := by
  intro R ht x y xy dx dy _
  exact marked028387622 R ht x y xy dx dy

theorem regular028388366 : Regular entry028388366 := by
  intro R ht x y xy dx dy _
  exact marked028388366 R ht x y xy dx dy

theorem regular028388367 : Regular entry028388367 := by
  intro R ht x y xy dx dy _
  exact marked028388367 R ht x y xy dx dy

theorem regular028388368 : Regular entry028388368 := by
  intro R ht x y xy dx dy _
  exact marked028388368 R ht x y xy dx dy

def core117865175 : Edges 14 := [(3,2), (3,1), (0,1), (0,4), (0,5), (0,6), (7,2), (7,8), (9,8), (10,2), (10,11), (12,11), (13,11)]

noncomputable def root117865175 : Rooting (edge core117865175) :=
  ⟨0,([0, 0, 3, 1, 0, 0, 0, 2, 7, 8, 2, 10, 11, 11]).get,([0, 1, 3, 2, 1, 1, 1, 4, 5, 6, 4, 5, 6, 6]).get,
    rfl,by decide,by decide,by decide⟩

noncomputable def labels117865175 : Fin 16 → TwoParents.Nodes (Fin 14) 1 1 :=
  ([.inl 2, .inl 3, .inl 1, .inl 0, .inl 4, .inl 5, .inl 6, .inr (.inl 0), .inl 7, .inl 8, .inr (.inr 0), .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get

theorem semidegree117865175 {V : Type} [Fintype V] (R : V → V → Prop) (ht : Tournament R) (x y : V)
    (xy : R x y) (deg : Deferred.Semidegree R 14) :
    ∃ f : Fin 16 ↪ V,f 3=x ∧ f 2=y ∧ ∀ i j,edge entry117865175.tree i j → R (f i) (f j) :=
  PortOrder.labelled_leaves (edge entry117865175.tree) (edge core117865175) root117865175 1 1 8 false
    (by decide) (by decide) (by decide) (by decide) ⟨labels117865175,by decide⟩ (by decide)
    3 2 rfl rfl R ht x y xy (by simpa using deg)

theorem regular117865175 : Regular entry117865175 := by
  intro R ht x y xy _ _ deg
  exact semidegree117865175 R ht x y xy deg

theorem regular124415525 : Regular entry124415525 := by
  intro R ht x y xy dx dy _
  exact marked124415525 R ht x y xy dx dy

theorem regular124415537 : Regular entry124415537 := by
  intro R ht x y xy dx dy _
  exact marked124415537 R ht x y xy dx dy

theorem regular124415561 : Regular entry124415561 := by
  intro R ht x y xy dx dy _
  exact marked124415561 R ht x y xy dx dy

theorem regular125393888 : Regular entry125393888 := by
  intro R ht x y xy dx dy _
  exact marked125393888 R ht x y xy dx dy

theorem regular125393889 : Regular entry125393889 := by
  intro R ht x y xy dx dy _
  exact marked125393889 R ht x y xy dx dy

theorem regular125393898 : Regular entry125393898 := by
  intro R ht x y xy dx dy _
  exact marked125393898 R ht x y xy dx dy

theorem regular125394024 : Regular entry125394024 := by
  intro R ht x y xy dx dy _
  exact marked125394024 R ht x y xy dx dy

theorem regular125394025 : Regular entry125394025 := by
  intro R ht x y xy dx dy _
  exact marked125394025 R ht x y xy dx dy

theorem regular125394034 : Regular entry125394034 := by
  intro R ht x y xy dx dy _
  exact marked125394034 R ht x y xy dx dy

theorem regular125394296 : Regular entry125394296 := by
  intro R ht x y xy dx dy _
  exact marked125394296 R ht x y xy dx dy

theorem regular125394297 : Regular entry125394297 := by
  intro R ht x y xy dx dy _
  exact marked125394297 R ht x y xy dx dy

theorem regular125394306 : Regular entry125394306 := by
  intro R ht x y xy dx dy _
  exact marked125394306 R ht x y xy dx dy

theorem regular125432633 : Regular entry125432633 := by
  intro R ht x y xy dx dy _
  exact marked125432633 R ht x y xy dx dy

theorem regular125432669 : Regular entry125432669 := by
  intro R ht x y xy dx dy _
  exact marked125432669 R ht x y xy dx dy

theorem regular206679362 : Regular entry206679362 := by
  intro R ht x y xy dx dy _
  exact marked206679362 R ht x y xy dx dy

theorem regular206683162 : Regular entry206683162 := by
  intro R ht x y xy dx dy _
  exact marked206683162 R ht x y xy dx dy

theorem regular214468140 : Regular entry214468140 := by
  intro R ht x y xy dx dy _
  exact marked214468140 R ht x y xy dx dy

def core215010824 : Edges 14 := [(2,1), (2,9), (3,1), (3,4), (5,4), (6,4), (7,4), (0,1), (8,0), (10,9), (10,11), (10,12), (10,13)]

noncomputable def root215010824 : Rooting (edge core215010824) :=
  ⟨0,([0, 0, 1, 1, 3, 4, 4, 4, 0, 2, 9, 10, 10, 10]).get,([0, 1, 2, 2, 3, 4, 4, 4, 1, 3, 4, 5, 5, 5]).get,
    rfl,by decide,by decide,by decide⟩

noncomputable def labels215010824 : Fin 16 → TwoParents.Nodes (Fin 14) 1 1 :=
  ([.inl 2, .inl 1, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 0, .inl 8, .inr (.inr 0), .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inr (.inl 0)]).get

theorem semidegree215010824 {V : Type} [Fintype V] (R : V → V → Prop) (ht : Tournament R) (x y : V)
    (xy : R x y) (deg : Deferred.Semidegree R 14) :
    ∃ f : Fin 16 ↪ V,f 7=x ∧ f 1=y ∧ ∀ i j,edge entry215010824.tree i j → R (f i) (f j) :=
  PortOrder.labelled_leaves (edge entry215010824.tree) (edge core215010824) root215010824 1 2 8 true
    (by decide) (by decide) (by decide) (by decide) ⟨labels215010824,by decide⟩ (by decide)
    7 1 rfl rfl R ht x y xy (by simpa using deg)

theorem regular215010824 : Regular entry215010824 := by
  intro R ht x y xy _ _ deg
  exact semidegree215010824 R ht x y xy deg

theorem regular215011848 : Regular entry215011848 := by
  intro R ht x y xy dx dy _
  exact marked215011848 R ht x y xy dx dy

theorem regular215330812 : Regular entry215330812 := by
  intro R ht x y xy dx dy _
  exact marked215330812 R ht x y xy dx dy

theorem regular215330815 : Regular entry215330815 := by
  intro R ht x y xy dx dy _
  exact marked215330815 R ht x y xy dx dy

theorem regular223998902 : Regular entry223998902 := by
  intro R ht x y xy dx dy _
  exact marked223998902 R ht x y xy dx dy

theorem regular224619413 : Regular entry224619413 := by
  intro R ht x y xy dx dy _
  exact marked224619413 R ht x y xy dx dy

theorem regular224619416 : Regular entry224619416 := by
  intro R ht x y xy dx dy _
  exact marked224619416 R ht x y xy dx dy

theorem regular224681309 : Regular entry224681309 := by
  intro R ht x y xy dx dy _
  exact marked224681309 R ht x y xy dx dy

theorem regular224681313 : Regular entry224681313 := by
  intro R ht x y xy dx dy _
  exact marked224681313 R ht x y xy dx dy

theorem regular303733016 : Regular entry303733016 := by
  intro R ht x y xy dx dy _
  exact marked303733016 R ht x y xy dx dy

theorem regular303733019 : Regular entry303733019 := by
  intro R ht x y xy dx dy _
  exact marked303733019 R ht x y xy dx dy

def core313765118 : Edges 14 := [(2,1), (2,3), (4,3), (4,5), (4,6), (7,3), (7,8), (7,9), (0,1), (0,10), (11,10), (11,12), (13,10)]

noncomputable def root313765118 : Rooting (edge core313765118) :=
  ⟨0,([0, 0, 1, 2, 3, 4, 4, 3, 7, 7, 0, 10, 11, 10]).get,([0, 1, 2, 3, 4, 5, 5, 4, 5, 5, 1, 2, 3, 2]).get,
    rfl,by decide,by decide,by decide⟩

noncomputable def labels313765118 : Fin 16 → TwoParents.Nodes (Fin 14) 1 1 :=
  ([.inl 1, .inl 2, .inl 3, .inl 4, .inr (.inl 0), .inl 5, .inl 6, .inl 7, .inr (.inr 0), .inl 8, .inl 9, .inl 0, .inl 10, .inl 11, .inl 12, .inl 13]).get

theorem semidegree313765118 {V : Type} [Fintype V] (R : V → V → Prop) (ht : Tournament R) (x y : V)
    (xy : R x y) (deg : Deferred.Semidegree R 14) :
    ∃ f : Fin 16 ↪ V,f 11=x ∧ f 0=y ∧ ∀ i j,edge entry313765118.tree i j → R (f i) (f j) :=
  PortOrder.labelled_leaves (edge entry313765118.tree) (edge core313765118) root313765118 1 4 7 true
    (by decide) (by decide) (by decide) (by decide) ⟨labels313765118,by decide⟩ (by decide)
    11 0 rfl rfl R ht x y xy (by simpa using deg)

theorem regular313765118 : Regular entry313765118 := by
  intro R ht x y xy _ _ deg
  exact semidegree313765118 R ht x y xy deg

def core313775104 : Edges 14 := [(0,2), (0,1), (3,2), (3,4), (3,7), (5,4), (6,4), (8,7), (9,7), (10,1), (10,11), (12,1), (12,13)]

noncomputable def root313775104 : Rooting (edge core313775104) :=
  ⟨0,([0, 0, 0, 2, 3, 4, 4, 3, 7, 7, 1, 10, 1, 12]).get,([0, 1, 1, 2, 3, 4, 4, 3, 4, 4, 2, 3, 2, 3]).get,
    rfl,by decide,by decide,by decide⟩

noncomputable def labels313775104 : Fin 16 → TwoParents.Nodes (Fin 14) 1 1 :=
  ([.inl 0, .inl 2, .inl 3, .inl 4, .inr (.inl 0), .inl 5, .inl 6, .inl 7, .inr (.inr 0), .inl 8, .inl 9, .inl 1, .inl 10, .inl 11, .inl 12, .inl 13]).get

theorem semidegree313775104 {V : Type} [Fintype V] (R : V → V → Prop) (ht : Tournament R) (x y : V)
    (xy : R x y) (deg : Deferred.Semidegree R 14) :
    ∃ f : Fin 16 ↪ V,f 0=x ∧ f 11=y ∧ ∀ i j,edge entry313775104.tree i j → R (f i) (f j) :=
  PortOrder.labelled_leaves (edge entry313775104.tree) (edge core313775104) root313775104 1 4 7 false
    (by decide) (by decide) (by decide) (by decide) ⟨labels313775104,by decide⟩ (by decide)
    0 11 rfl rfl R ht x y xy (by simpa using deg)

theorem regular313775104 : Regular entry313775104 := by
  intro R ht x y xy _ _ deg
  exact semidegree313775104 R ht x y xy deg

theorem regular314065084 : Regular entry314065084 := by
  intro R ht x y xy dx dy _
  exact marked314065084 R ht x y xy dx dy

theorem regular314128340 : Regular entry314128340 := by
  intro R ht x y xy dx dy _
  exact marked314128340 R ht x y xy dx dy

theorem regular314131412 : Regular entry314131412 := by
  intro R ht x y xy dx dy _
  exact marked314131412 R ht x y xy dx dy

theorem regular314892748 : Regular entry314892748 := by
  intro R ht x y xy dx dy _
  exact marked314892748 R ht x y xy dx dy

theorem regular318015378 : Regular entry318015378 := by
  intro R ht x y xy dx dy _
  exact marked318015378 R ht x y xy dx dy

theorem regular320019001 : Regular entry320019001 := by
  intro R ht x y xy dx dy _
  exact marked320019001 R ht x y xy dx dy

theorem regular320019028 : Regular entry320019028 := by
  intro R ht x y xy dx dy _
  exact marked320019028 R ht x y xy dx dy

theorem regular320019029 : Regular entry320019029 := by
  intro R ht x y xy dx dy _
  exact marked320019029 R ht x y xy dx dy

theorem regular320113264 : Regular entry320113264 := by
  intro R ht x y xy dx dy _
  exact marked320113264 R ht x y xy dx dy

theorem regular320113268 : Regular entry320113268 := by
  intro R ht x y xy dx dy _
  exact marked320113268 R ht x y xy dx dy

theorem regular320113304 : Regular entry320113304 := by
  intro R ht x y xy dx dy _
  exact marked320113304 R ht x y xy dx dy

theorem regular320113308 : Regular entry320113308 := by
  intro R ht x y xy dx dy _
  exact marked320113308 R ht x y xy dx dy

theorem regular324186650 : Regular entry324186650 := by
  intro R ht x y xy dx dy _
  exact marked324186650 R ht x y xy dx dy

theorem regular326495930 : Regular entry326495930 := by
  intro R ht x y xy dx dy _
  exact marked326495930 R ht x y xy dx dy

theorem regular326495956 : Regular entry326495956 := by
  intro R ht x y xy dx dy _
  exact marked326495956 R ht x y xy dx dy

theorem regular326495960 : Regular entry326495960 := by
  intro R ht x y xy dx dy _
  exact marked326495960 R ht x y xy dx dy

theorem regular327143148 : Regular entry327143148 := by
  intro R ht x y xy dx dy _
  exact marked327143148 R ht x y xy dx dy

theorem regular329254634 : Regular entry329254634 := by
  intro R ht x y xy dx dy _
  exact marked329254634 R ht x y xy dx dy

theorem regular329254946 : Regular entry329254946 := by
  intro R ht x y xy dx dy _
  exact marked329254946 R ht x y xy dx dy

theorem regular329254970 : Regular entry329254970 := by
  intro R ht x y xy dx dy _
  exact marked329254970 R ht x y xy dx dy

theorem regular329255004 : Regular entry329255004 := by
  intro R ht x y xy dx dy _
  exact marked329255004 R ht x y xy dx dy

def AllRegular : List PortOrder.Entry → Prop
  | [] => True
  | e::tail => Regular e ∧ AllRegular tail

theorem checked_regular : AllRegular catalog :=
  ⟨regular013945478, regular013956359, regular016043136, regular016043139, regular025938378, regular028385210, regular028385211, regular028385212, regular028385219, regular028385220, regular028385221, regular028385228, regular028385229, regular028385236, regular028387620, regular028387621, regular028387622, regular028388366, regular028388367, regular028388368, regular117865175, regular124415525, regular124415537, regular124415561, regular125393888, regular125393889, regular125393898, regular125394024, regular125394025, regular125394034, regular125394296, regular125394297, regular125394306, regular125432633, regular125432669, regular206679362, regular206683162, regular214468140, regular215010824, regular215011848, regular215330812, regular215330815, regular223998902, regular224619413, regular224619416, regular224681309, regular224681313, regular303733016, regular303733019, regular313765118, regular313775104, regular314065084, regular314128340, regular314131412, regular314892748, regular318015378, regular320019001, regular320019028, regular320019029, regular320113264, regular320113268, regular320113304, regular320113308, regular324186650, regular326495930, regular326495956, regular326495960, regular327143148, regular329254634, regular329254946, regular329254970, regular329255004, True.intro⟩

private theorem on_list (L : List PortOrder.Entry) (h : AllRegular L) (i : Fin L.length) : Regular (L.get i) := by
  induction L with
  | nil => exact i.elim0
  | cons a t ih =>
    cases i using Fin.cases with
    | zero => exact h.1
    | succ p => exact ih h.2 p

theorem all_near_regular (i : Fin 72) : Regular (catalog.get i) := on_list catalog checked_regular i

end SumnerLocal.ThreeArmBounds.Pivot.PortBatch

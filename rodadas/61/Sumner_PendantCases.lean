import Sumner_PendantLabels
import Sumner_PendantPiecesLayer31x01

namespace SumnerLocal.ThreeArmBounds.Pivot.PendantCases
open MixedBrooms SinkExtension AdaptiveReserve
open MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed

set_option maxHeartbeats 3500000
set_option maxRecDepth 20000

noncomputable def catalog : List PendantPivot.Record := [site028385220v2o, site028385221v2o, site028385228v2o, site028385229v2o, site028385236v0o, site329254970v0i, site028385209v0o, site029982737v0o, site030184618v1o, site030184620v1o, site030184635v1o, site030184637v1o, site030184648v1o, site030184648v6o, site030184650v1o, site030184650v6o, site030184652v6o, site030184658v1o, site030184658v6o, site030184660v6o, site030184666v1o, site030184668v1o, site030184679v1o, site030184679v6o, site030184681v1o, site030184681v6o, site030184683v6o, site030184690v1o, site030184690v6o, site030184692v6o, site030184698v1o, site030184700v1o, site030184707v1o, site030184707v6o, site030184709v1o, site030184709v6o, site030184713v1o, site030184713v6o, site030184714v1o, site030184714v6o, site030184714v11o, site030184716v1o, site030184716v6o, site030184716v11o, site030184721v1o, site030184721v6o, site030184721v11o, site030184722v1o, site030184722v6o, site030184722v11o, site131402546v2o, site131402546v7o, site131402666v2i, site131402666v7i, site131402672v2i, site213639142v3o, site224216168v1o, site224216634v1i, site224216674v1i, site226798820v0o, site226798825v0o, site226798826v0o, site226798831v0o]

theorem original_labels : site028385220v2o.tree=PortBatch.entry028385220.tree ∧ site028385221v2o.tree=PortBatch.entry028385221.tree ∧ site028385228v2o.tree=PortBatch.entry028385228.tree ∧ site028385229v2o.tree=PortBatch.entry028385229.tree ∧ site028385236v0o.tree=PortBatch.entry028385236.tree ∧ site329254970v0i.tree=PortBatch.entry329254970.tree := by decide

theorem all_sites (i : Fin 63) (r t extra : ℕ) (h : (catalog.get i).margin≤r+2*t+extra) (ok : (catalog.get i).prunedExtra t≤extra) :
    Universal (PendantPivot.Growth (edge (catalog.get i).tree) (catalog.get i).pivot
      (catalog.get i).outgoing r t) (29+2*r+2*t+extra) := (catalog.get i).certified r t extra h ok

theorem six_strong (i : Fin 6) (r t : ℕ) :
    Universal (PendantPivot.Growth (edge (catalog.get (i.castLE (by decide))).tree)
      (catalog.get (i.castLE (by decide))).pivot (catalog.get (i.castLE (by decide))).outgoing r t)
      (29+2*r+2*t) := by
  have zero : ∀ j : Fin 6,(catalog.get (j.castLE (by decide))).margin=0 := by decide
  have enough : ∀ j : Fin 6, (catalog.get (j.castLE (by decide))).prunedExtra = fun _ => 0 := by
    intro j
    have h : ∀ k : Fin 6, k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 := by decide
    rcases h j with rfl|rfl|rfl|rfl|rfl|rfl <;> rfl
  exact @all_sites (i.castLE (by decide)) r t 0 (by rw [zero i]; omega) (by simp [enough i])

theorem outside_from_one (i : Fin 57) (r t : ℕ) (ht : 1≤t)
    (core : (catalog.get (i.natAdd 6)).prunedExtra t≤1) :
    Universal (PendantPivot.Growth (edge (catalog.get (i.natAdd 6)).tree)
      (catalog.get (i.natAdd 6)).pivot (catalog.get (i.natAdd 6)).outgoing r t)
      (30+2*r+2*t) := by
  have bound : ∀ j : Fin 57,(catalog.get (j.natAdd 6)).margin≤3 := by decide
  intro V _ R law size; exact all_sites (i.natAdd 6) r t 1 (by have := bound i; omega) core R law (by omega)

end SumnerLocal.ThreeArmBounds.Pivot.PendantCases

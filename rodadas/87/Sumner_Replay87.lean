import Lean.Replay
import Lean.Compiler.Old
import Lean

open Lean

private def compilerAux : Name → Bool
  | .str _ tail => tail == "_cstage1" || tail == "_cstage2" || tail == "_unsafe_rec" ||
      tail.startsWith "_spec_" || tail.startsWith "_elambda_"
  | _ => false

private def compilerLambda (env : Environment) (name : Name) : Bool :=
  match name with
  | .str parent last =>
    match (last.drop "_elambda_".length).toNat?, env.find? parent with
    | some n, some (.defnInfo _) => Compiler.mkEagerLambdaLiftingName parent n == name
    | _, _ => false
  | _ => false

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let base ← importModules #[{module := `Sumner_SevenParents86}, {module := `Sumner_Independent85},
    {module := `Sumner_TwoPivotCriterion}, {module := `Sumner_RootSlackLabels}] {}
  let built ← importModules #[{module := `Sumner_PinnedExample87}, {module := `Sumner_SpineFamily87}] {}
  let fresh := built.constants.toList.filter (fun (name, _) => (base.find? name).isNone)
  let mut declarations : HashMap Name ConstantInfo := {}
  let mut runtime : NameSet := {}
  for (name, info) in fresh do
    if let .axiomInfo _ := info then
      unless info.isUnsafe && compilerLambda built name do
        throw (IO.userError s!"unexpected axiom {name}")
      runtime := runtime.insert name
    else if info.isUnsafe || info.isPartial then
      unless compilerAux name do throw (IO.userError s!"unexpected unsafe declaration {name}")
      runtime := runtime.insert name
    else
      declarations := declarations.insert name info
  for (name, info) in declarations.toList do
    for dep in info.getUsedConstantsAsSet do
      if runtime.contains dep then
        throw (IO.userError s!"{name} refers to compiler auxiliary {dep}")
  let checked ← base.replay declarations
  for (name, _) in declarations.toList do
    unless (checked.find? name).isSome do throw (IO.userError s!"declaration missing: {name}")
  for target in [
    `SumnerLocal.ThreeArmBounds.Pivot.Round87.mem_succ,
    `SumnerLocal.ThreeArmBounds.Pivot.Round87.mem_pred,
    `SumnerLocal.ThreeArmBounds.Pivot.Round87.score_floor,
    `SumnerLocal.ThreeArmBounds.Pivot.Round87.seven_scores,
    `SumnerLocal.ThreeArmBounds.Pivot.Round87.triangle_scores,
    `SumnerLocal.ThreeArmBounds.Pivot.Round87.unique_common,
    `SumnerLocal.ThreeArmBounds.Pivot.Round87.pin_parent,
    `SumnerLocal.ThreeArmBounds.Pivot.Round87.missed_iff,
    `SumnerLocal.ThreeArmBounds.Pivot.Round87.twenty_eight,
    `SumnerLocal.ThreeArmBounds.Pivot.Round87.avoid_set_of_bound,
    `SumnerLocal.ThreeArmBounds.Pivot.Round87.root_in_eligible,
    `SumnerLocal.ThreeArmBounds.Pivot.Round87.finish_one_triple,
    `SumnerLocal.ThreeArmBounds.Pivot.Round87.fifteen_of_three,
    `SumnerLocal.ThreeArmBounds.Pivot.Round87.finish_fourteen,
    `SumnerLocal.ThreeArmBounds.Pivot.Round87.finish_of_pruned_bound,
    `SumnerLocal.ThreeArmBounds.Pivot.Round87.unique_predecessor,
    `SumnerLocal.ThreeArmBounds.Pivot.Round87.same_sign_gain,
    `SumnerLocal.ThreeArmBounds.Pivot.Round87.opposite_sign_gain,
    `SumnerLocal.ThreeArmBounds.Pivot.Round87.PinnedExample.good_profile,
    `SumnerLocal.ThreeArmBounds.Pivot.Round87.PinnedExample.bad_profile,
    `SumnerLocal.ThreeArmBounds.Pivot.Round87.PinnedExample.every_slot,
    `SumnerLocal.ThreeArmBounds.Pivot.Round87.PinnedExample.adverse_core,
    `SumnerLocal.ThreeArmBounds.Pivot.Round87.PinnedExample.calibration,
    `SumnerLocal.ThreeArmBounds.Pivot.Round87.pinned_pruning,
    `SumnerLocal.ThreeArmBounds.Pivot.Round87.SpineData.flip0_bound,
    `SumnerLocal.ThreeArmBounds.Pivot.Round87.SpineData.flip1_bound,
    `SumnerLocal.ThreeArmBounds.Pivot.Round87.SpineData.middle0,
    `SumnerLocal.ThreeArmBounds.Pivot.Round87.SpineData.middle1,
    `SumnerLocal.ThreeArmBounds.Pivot.Round87.SpineData.middle2,
    `SumnerLocal.ThreeArmBounds.Pivot.Round87.SpineData.flip2_bound,
    `SumnerLocal.ThreeArmBounds.Pivot.Round87.SpineData.middle3,
    `SumnerLocal.ThreeArmBounds.Pivot.Round87.SpineData.middle4,
    `SumnerLocal.ThreeArmBounds.Pivot.Round87.SpineData.middle5,
    `SumnerLocal.ThreeArmBounds.Pivot.Round87.SpineData.middle6,
    `SumnerLocal.ThreeArmBounds.Pivot.Round87.SpineData.middle7,
    `SumnerLocal.ThreeArmBounds.Pivot.Round87.SpineData.middle8,
    `SumnerLocal.ThreeArmBounds.Pivot.Round87.SpineData.flip4_bound,
    `SumnerLocal.ThreeArmBounds.Pivot.Round87.SpineData.middle9,
    `SumnerLocal.ThreeArmBounds.Pivot.Round87.SpineData.flip5_bound,
    `SumnerLocal.ThreeArmBounds.Pivot.Round87.SpineData.flip6_bound,
    `SumnerLocal.ThreeArmBounds.Pivot.Round87.SpineData.middle10,
    `SumnerLocal.ThreeArmBounds.Pivot.Round87.SpineData.flip7_bound,
    `SumnerLocal.ThreeArmBounds.Pivot.Round87.SpineData.middle11,
    `SumnerLocal.ThreeArmBounds.Pivot.Round87.SpineData.middle12,
    `SumnerLocal.ThreeArmBounds.Pivot.Round87.SpineData.middle13,
    `SumnerLocal.ThreeArmBounds.Pivot.Round87.SpineFamily.first_reversal,
    `SumnerLocal.ThreeArmBounds.Pivot.Round87.SpineFamily.labelled_reversal,
    `SumnerLocal.ThreeArmBounds.Pivot.Round87.SpineFamily.order,
    `SumnerLocal.ThreeArmBounds.Pivot.Round87.SpineFamily.independent,
    `SumnerLocal.ThreeArmBounds.Pivot.Round87.SpineFamily.one_more,
    `SumnerLocal.ThreeArmBounds.Pivot.Round87.SpineFamily.pruned_three_reservations,
    `SumnerLocal.ThreeArmBounds.Pivot.Round87.SpineFamily.exactly_one_reversal,
    `SumnerLocal.ThreeArmBounds.Pivot.Round87.SpineFamily.seven_certificates] do
    unless declarations.contains target do throw (IO.userError s!"target missing: {target}")
  IO.println s!"Kernel replay succeeded for {declarations.toList.length} declarations in the round-87 modules."
  IO.println s!"Compiler-only auxiliaries excluded: {runtime.toList.length}. No checked declaration depends on them."

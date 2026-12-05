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
  let base ← importModules #[{module := `Sumner_AdaptiveFive}] {}
  let built ← importModules #[{module := `Sumner_DirectionExamples}] {}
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
    `SumnerLocal.ThreeArmBounds.Pivot.LeafHall.Exchange.DirectedHall.split_rank,
    `SumnerLocal.ThreeArmBounds.Pivot.LeafHall.Exchange.DirectedHall.failure_iff,
    `SumnerLocal.ThreeArmBounds.Pivot.LeafHall.Exchange.DirectedHall.extension_failure,
    `SumnerLocal.ThreeArmBounds.Pivot.LeafHall.Exchange.DirectedHall.room_cover,
    `SumnerLocal.ThreeArmBounds.Pivot.LeafHall.Exchange.DirectedHall.opposite_bound,
    `SumnerLocal.ThreeArmBounds.Pivot.LeafHall.Exchange.DirectedHall.deficiency_iff,
    `SumnerLocal.ThreeArmBounds.Pivot.LeafHall.Exchange.DirectedHall.common_of_envelope,
    `SumnerLocal.ThreeArmBounds.Pivot.LeafHall.Exchange.DirectionExamples.host_profile,
    `SumnerLocal.ThreeArmBounds.Pivot.LeafHall.Exchange.DirectionExamples.robust_cut,
    `SumnerLocal.ThreeArmBounds.Pivot.LeafHall.Exchange.DirectionExamples.full_copies,
    `SumnerLocal.ThreeArmBounds.Pivot.LeafHall.Exchange.DirectionExamples.in_room,
    `SumnerLocal.ThreeArmBounds.Pivot.LeafHall.Exchange.DirectionExamples.legal_iff,
    `SumnerLocal.ThreeArmBounds.Pivot.LeafHall.Exchange.DirectionExamples.sound,
    `SumnerLocal.ThreeArmBounds.Pivot.LeafHall.Exchange.DirectionExamples.board_at,
    `SumnerLocal.ThreeArmBounds.Pivot.LeafHall.Exchange.DirectionExamples.directions_at,
    `SumnerLocal.ThreeArmBounds.Pivot.LeafHall.Exchange.DirectionExamples.demands,
    `SumnerLocal.ThreeArmBounds.Pivot.LeafHall.Exchange.DirectionExamples.residual_rows,
    `SumnerLocal.ThreeArmBounds.Pivot.LeafHall.Exchange.DirectionExamples.score_table,
    `SumnerLocal.ThreeArmBounds.Pivot.LeafHall.Exchange.DirectionExamples.find_row,
    `SumnerLocal.ThreeArmBounds.Pivot.LeafHall.Exchange.DirectionExamples.exact_scores,
    `SumnerLocal.ThreeArmBounds.Pivot.LeafHall.Exchange.DirectionExamples.opposite_examples,
    `SumnerLocal.ThreeArmBounds.Pivot.LeafHall.Exchange.DirectionExamples.blocked_middle,
    `SumnerLocal.ThreeArmBounds.Pivot.LeafHall.Exchange.DirectionExamples.open_middle,
    `SumnerLocal.ThreeArmBounds.Pivot.LeafHall.Exchange.DirectionExamples.all_outgoing,
    `SumnerLocal.ThreeArmBounds.Pivot.LeafHall.Exchange.DirectionExamples.no_common,
    `SumnerLocal.ThreeArmBounds.Pivot.LeafHall.Exchange.DirectionExamples.shared_pair] do
    unless declarations.contains target do throw (IO.userError s!"target missing: {target}")
  IO.println s!"Kernel replay succeeded for {declarations.toList.length} declarations in the round-80 modules."
  IO.println s!"Compiler-only auxiliaries excluded: {runtime.toList.length}. No checked declaration depends on them."

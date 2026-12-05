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
  let base ← importModules #[{module := `Sumner_DirectionExamples}] {}
  let built ← importModules #[{module := `Sumner_SevenSiteColumns}] {}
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
    `SumnerLocal.ThreeArmBounds.Pivot.LeafHall.Exchange.CriticalColumns.hall_bound,
    `SumnerLocal.ThreeArmBounds.Pivot.LeafHall.Exchange.CriticalColumns.union_tight,
    `SumnerLocal.ThreeArmBounds.Pivot.LeafHall.Exchange.CriticalColumns.largest_spec,
    `SumnerLocal.ThreeArmBounds.Pivot.LeafHall.Exchange.CriticalColumns.forced_card,
    `SumnerLocal.ThreeArmBounds.Pivot.LeafHall.Exchange.CriticalColumns.loss_iff,
    `SumnerLocal.ThreeArmBounds.Pivot.LeafHall.Exchange.CriticalColumns.threshold,
    `SumnerLocal.ThreeArmBounds.Pivot.LeafHall.Exchange.CriticalColumns.all_blocked,
    `SumnerLocal.ThreeArmBounds.Pivot.LeafHall.Exchange.TerminalPair.parent_site,
    `SumnerLocal.ThreeArmBounds.Pivot.LeafHall.Exchange.TerminalPair.fixed_site,
    `SumnerLocal.ThreeArmBounds.Pivot.LeafHall.Exchange.TerminalPair.room_after,
    `SumnerLocal.ThreeArmBounds.Pivot.LeafHall.Exchange.TerminalPair.provisional_row,
    `SumnerLocal.ThreeArmBounds.Pivot.LeafHall.Exchange.TerminalPair.sound,
    `SumnerLocal.ThreeArmBounds.Pivot.LeafHall.Exchange.TerminalPair.mem_exits,
    `SumnerLocal.ThreeArmBounds.Pivot.LeafHall.Exchange.TerminalPair.by_exit,
    `SumnerLocal.ThreeArmBounds.Pivot.LeafHall.Exchange.TerminalPair.mixed_iff,
    `SumnerLocal.ThreeArmBounds.Pivot.LeafHall.Exchange.TerminalPair.leafless_iff,
    `SumnerLocal.ThreeArmBounds.Pivot.LeafHall.Exchange.TerminalPair.at_global_maximum,
    `SumnerLocal.ThreeArmBounds.Pivot.LeafHall.Exchange.TerminalPair.exit_iff,
    `SumnerLocal.ThreeArmBounds.Pivot.LeafHall.Exchange.TerminalPair.pool_gain,
    `SumnerLocal.ThreeArmBounds.Pivot.LeafHall.Exchange.TerminalPair.pool_gain_of_size,
    `SumnerLocal.ThreeArmBounds.Pivot.LeafHall.Exchange.SevenSite.host_profile,
    `SumnerLocal.ThreeArmBounds.Pivot.LeafHall.Exchange.SevenSite.robust_cut,
    `SumnerLocal.ThreeArmBounds.Pivot.LeafHall.Exchange.SevenSite.full_copy,
    `SumnerLocal.ThreeArmBounds.Pivot.LeafHall.Exchange.SevenSite.ends_inside,
    `SumnerLocal.ThreeArmBounds.Pivot.LeafHall.Exchange.SevenSite.four_mobile,
    `SumnerLocal.ThreeArmBounds.Pivot.LeafHall.Exchange.SevenSite.one_mobile,
    `SumnerLocal.ThreeArmBounds.Pivot.LeafHall.Exchange.SevenSite.initial_rank,
    `SumnerLocal.ThreeArmBounds.Pivot.LeafHall.Exchange.SevenSite.full_gives_eight,
    `SumnerLocal.ThreeArmBounds.Pivot.LeafHall.Exchange.SevenSite.provisional_eight,
    `SumnerLocal.ThreeArmBounds.Pivot.LeafHall.Exchange.SevenSite.exact_columns,
    `SumnerLocal.ThreeArmBounds.Pivot.LeafHall.Exchange.SevenSite.pair_exits,
    `SumnerLocal.ThreeArmBounds.Pivot.LeafHall.Exchange.SevenSite.rank_after_neighbor,
    `SumnerLocal.ThreeArmBounds.Pivot.LeafHall.Exchange.SevenSite.necessary_moves,
    `SumnerLocal.ThreeArmBounds.Pivot.LeafHall.Exchange.SevenSite.minimum_attained] do
    unless declarations.contains target do throw (IO.userError s!"target missing: {target}")
  IO.println s!"Kernel replay succeeded for {declarations.toList.length} declarations in the round-81 modules."
  IO.println s!"Compiler-only auxiliaries excluded: {runtime.toList.length}. No checked declaration depends on them."

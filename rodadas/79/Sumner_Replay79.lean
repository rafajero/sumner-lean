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
  let base ← importModules #[{module := `Sumner_Pool17}] {}
  let built ← importModules #[{module := `Sumner_AdaptiveFive}] {}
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
    `SumnerLocal.ThreeArmBounds.Pivot.LeafHall.Exchange.FixedSlot.uses_iff,
    `SumnerLocal.ThreeArmBounds.Pivot.LeafHall.Exchange.FixedSlot.atLeaf_iff,
    `SumnerLocal.ThreeArmBounds.Pivot.LeafHall.Exchange.FixedSlot.vacated_iff,
    `SumnerLocal.ThreeArmBounds.Pivot.LeafHall.Exchange.FixedSlot.remaining_count,
    `SumnerLocal.ThreeArmBounds.Pivot.LeafHall.Exchange.FixedSlot.saturated_image,
    `SumnerLocal.ThreeArmBounds.Pivot.LeafHall.Exchange.FixedSlot.tight_pin_iff,
    `SumnerLocal.ThreeArmBounds.Pivot.LeafHall.Exchange.FixedSlot.flexible_iff,
    `SumnerLocal.ThreeArmBounds.Pivot.LeafHall.Exchange.Forced17.OldSite.forced_pair,
    `SumnerLocal.ThreeArmBounds.Pivot.LeafHall.Exchange.Forced17.OldSite.repair_iff_rows,
    `SumnerLocal.ThreeArmBounds.Pivot.LeafHall.Exchange.Forced17.OldSite.capacity_iff,
    `SumnerLocal.ThreeArmBounds.Pivot.LeafHall.Exchange.Forced17.OldSite.common_five,
    `SumnerLocal.ThreeArmBounds.Pivot.LeafHall.Exchange.Forced17.OldSite.five_necessary,
    `SumnerLocal.ThreeArmBounds.Pivot.LeafHall.Exchange.Forced17.OldSite.adaptive_iff] do
    unless declarations.contains target do throw (IO.userError s!"target missing: {target}")
  IO.println s!"Kernel replay succeeded for {declarations.toList.length} declarations in the round-79 modules."
  IO.println s!"Compiler-only auxiliaries excluded: {runtime.toList.length}. No checked declaration depends on them."

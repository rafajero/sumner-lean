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
  let base ← importModules #[{module := `Sumner_FixedParents}] {}
  let built ← importModules #[{module := `Sumner_Pool17}] {}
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
    `SumnerLocal.ThreeArmBounds.Pivot.LeafHall.Exchange.Blocks.tight_cover,
    `SumnerLocal.ThreeArmBounds.Pivot.LeafHall.Exchange.Blocks.one_block,
    `SumnerLocal.ThreeArmBounds.Pivot.LeafHall.Exchange.Blocks.two_blocks,
    `SumnerLocal.ThreeArmBounds.Pivot.LeafHall.Exchange.MixedParent.partition,
    `SumnerLocal.ThreeArmBounds.Pivot.LeafHall.Exchange.MixedParent.threshold,
    `SumnerLocal.ThreeArmBounds.Pivot.LeafHall.Exchange.MixedParent.other_close,
    `SumnerLocal.ThreeArmBounds.Pivot.LeafHall.Exchange.MixedParent.relocation_iff,
    `SumnerLocal.ThreeArmBounds.Pivot.LeafHall.Exchange.MixedParent.total_at_sumner,
    `SumnerLocal.ThreeArmBounds.Pivot.LeafHall.Exchange.MixedParent.full_rank_iff,
    `SumnerLocal.ThreeArmBounds.Pivot.LeafHall.Exchange.MixedParent.full_relocation_at_sumner,
    `SumnerLocal.ThreeArmBounds.Pivot.LeafHall.Exchange.MixedParent.reserved_blocks,
    `SumnerLocal.ThreeArmBounds.Pivot.LeafHall.Exchange.MixedParent.exists_reserved,
    `SumnerLocal.ThreeArmBounds.Pivot.LeafHall.Exchange.Forced17.ParentMoves.complete_iff,
    `SumnerLocal.ThreeArmBounds.Pivot.LeafHall.Exchange.Forced17.ParentMoves.destination_counts,
    `SumnerLocal.ThreeArmBounds.Pivot.LeafHall.Exchange.Forced17.ParentMoves.five_site_repair] do
    unless declarations.contains target do throw (IO.userError s!"target missing: {target}")
  IO.println s!"Kernel replay succeeded for {declarations.toList.length} declarations in the round-78 modules."
  IO.println s!"Compiler-only auxiliaries excluded: {runtime.toList.length}. No checked declaration depends on them."

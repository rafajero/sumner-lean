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

private def specializationParts : Name → Option (Name × Name)
  | .str stem last =>
    if last == "_at" then some (stem, .anonymous)
    else (specializationParts stem).map (fun (orig, owner) => (orig, .str owner last))
  | _ => none

private def compilerFinsetSpec (env : Environment) (name : Name) : Bool :=
  match name with
  | .str stem last =>
    match (last.drop "_spec_".length).toNat?, specializationParts stem with
    | some k, some (op, owner) =>
      last == "_spec_" ++ toString k && (op == `List.elem || op == `Multiset.ndinsert) &&
        match env.find? owner with
        | some (.defnInfo _) => true
        | _ => false
    | _, _ => false
  | _ => false

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let base ← importModules #[{module := `Sumner_ForkSavingsLabels}] {}
  let built ← importModules #[{module := `Sumner_BilateralLabels}, {module := `Sumner_PathSavingsLabels}] {}
  let fresh := built.constants.toList.filter (fun (name, _) => (base.find? name).isNone)
  let mut declarations : HashMap Name ConstantInfo := {}
  let mut runtime : NameSet := {}
  for (name, info) in fresh do
    if let .axiomInfo _ := info then
      unless info.isUnsafe && (compilerLambda built name || compilerFinsetSpec built name) do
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
    `SumnerLocal.ThreeArmBounds.Pivot.BranchJoin.borrowed,
    `SumnerLocal.ThreeArmBounds.Pivot.BilateralFork.regular_fork,
    `SumnerLocal.ThreeArmBounds.Pivot.BilateralFork.four_saved,
    `SumnerLocal.ThreeArmBounds.Pivot.BilateralFork.positive,
    `SumnerLocal.ThreeArmBounds.Pivot.BilateralFork.extendSite,
    `SumnerLocal.ThreeArmBounds.Pivot.FourVertexPath.spanning,
    `SumnerLocal.ThreeArmBounds.Pivot.FourVertexPath.exchange,
    `SumnerLocal.ThreeArmBounds.Pivot.FourVertexPath.inherits,
    `SumnerLocal.ThreeArmBounds.Pivot.FourVertexPath.regular_path,
    `SumnerLocal.ThreeArmBounds.Pivot.FourVertexPath.four_saved,
    `SumnerLocal.ThreeArmBounds.Pivot.FourVertexPath.savingsAt] do
    unless declarations.contains target do throw (IO.userError s!"target missing: {target}")
  IO.println s!"Kernel replay succeeded for {declarations.toList.length} declarations in the round-70 structural modules."
  IO.println s!"Compiler-only auxiliaries excluded: {runtime.toList.length}. No checked declaration depends on them."

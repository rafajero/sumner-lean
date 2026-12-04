import Lean.Replay
import Lean.Compiler.Old
import Lean

/-! Recheck the increment over the previously verified mixed-branch module. -/
open Lean

private def compilerAux : Name → Bool
  | .str _ tail => tail == "_cstage1" || tail == "_cstage2" || tail == "_unsafe_rec" ||
      tail.startsWith "_spec_" || tail.startsWith "_elambda_"
  | _ => false

/-- The old compiler records eager lambda lifts as unsafe runtime constants.
Require its exact name constructor and a real owning definition. -/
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

/-- The finite root sets specialize membership and insertion. Check both the
library operation and the definition that owns the generated specialization. -/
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
  let base ← importModules #[{module := `Sumner_MixedBranch}] {}
  let built ← importModules #[{module := `Sumner_PendantSharp}] {}
  let mut fresh : HashMap Name ConstantInfo := {}
  for (name, info) in built.constants.toList do
    if (base.find? name).isNone then
      fresh := fresh.insert name info
  for target in [
    `SumnerLocal.ThreeArmBounds.Pivot.PendantPivot.few_predecessors,
    `SumnerLocal.ThreeArmBounds.Pivot.PendantPivot.at_counts,
    `SumnerLocal.ThreeArmBounds.Pivot.PendantPivot.all_counts,
    `SumnerLocal.ThreeArmBounds.Pivot.PendantPivot.from_smaller,
    `SumnerLocal.ThreeArmBounds.Pivot.PendantPivot.through_base,
    `SumnerLocal.ThreeArmBounds.Pivot.PendantPivot.labelled,
    `SumnerLocal.ThreeArmBounds.Pivot.PendantCases.original_labels,
    `SumnerLocal.ThreeArmBounds.Pivot.PendantCases.six_strong,
    `SumnerLocal.ThreeArmBounds.Pivot.PendantCases.all_sites,
    `SumnerLocal.ThreeArmBounds.Pivot.PendantCases.cores_free,
    `SumnerLocal.ThreeArmBounds.Pivot.PendantCases.at_margin,
    `SumnerLocal.ThreeArmBounds.Pivot.PendantCases.outside_positive,
    `SumnerLocal.ThreeArmBounds.Pivot.PendantFamilies.same_sites,
    `SumnerLocal.ThreeArmBounds.Pivot.PendantFamilies.all_counts,
    `SumnerLocal.ThreeArmBounds.Pivot.PendantFamilies.strong,
    `SumnerLocal.ThreeArmBounds.Pivot.PendantFamilies.outside_uniform,
    `SumnerLocal.ThreeArmBounds.Pivot.PendantFamilies.outside_counts,
    `SumnerLocal.ThreeArmBounds.Pivot.PendantFamilies.sharp_except_five] do
    unless fresh.contains target do throw (IO.userError s!"missing target {target}")
  let mut checkedDecls : HashMap Name ConstantInfo := {}
  let mut runtime : NameSet := {}
  let mut lifted : Nat := 0
  let mut specialized : Nat := 0
  for (name, info) in fresh.toList do
    if let .axiomInfo _ := info then
      unless info.isUnsafe do throw (IO.userError s!"unexpected project axiom {name}")
      if compilerLambda built name then lifted := lifted+1
      else if compilerFinsetSpec built name then specialized := specialized+1
      else throw (IO.userError s!"unexpected runtime axiom {name}")
      runtime := runtime.insert name
    else if info.isUnsafe || info.isPartial then
      unless compilerAux name do throw (IO.userError s!"unexpected unsafe declaration {name}")
      runtime := runtime.insert name
    else
      checkedDecls := checkedDecls.insert name info
  for (name, info) in checkedDecls.toList do
    for dep in info.getUsedConstantsAsSet do
      if runtime.contains dep then throw (IO.userError s!"{name} refers to a compiler helper {dep}")
  let checked ← base.replay checkedDecls
  for (name, _) in checkedDecls.toList do
    unless (checked.find? name).isSome do throw (IO.userError s!"declaration missing after replay: {name}")
  IO.println s!"Kernel replay succeeded for {checkedDecls.toList.length} declarations in the round-61 increment above the checked imports."
  IO.println s!"Compiler-only auxiliaries excluded: {runtime.toList.length}, including {lifted} unsafe eager lambda lifts and {specialized} runtime specializations. No checked declaration depends on them."

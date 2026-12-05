import Lean.Replay
import Lean.Compiler.Old
import Lean

/-! Recheck the named module increments against their compiled direct imports. -/
open Lean

private def compilerAux : Name → Bool
  | .str _ tail => tail == "_cstage1" || tail == "_cstage2" || tail == "_unsafe_rec" ||
      tail.startsWith "_spec_" || tail.startsWith "_elambda_"
  | _ => false

/-- The old compiler records eager lambda lifts as unsafe runtime constants.
Require its exact name constructor and a real owning definition. -/
private def compilerLambda (lookup : Name → Option ConstantInfo) (name : Name) : Bool :=
  match name with
  | .str parent last =>
    match (last.drop "_elambda_".length).toNat?, lookup parent with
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
private def compilerFinsetSpec (lookup : Name → Option ConstantInfo) (name : Name) : Bool :=
  match name with
  | .str stem last =>
    match (last.drop "_spec_".length).toNat?, specializationParts stem with
    | some k, some (op, owner) =>
      last == "_spec_" ++ toString k && (op == `List.elem || op == `Multiset.ndinsert) &&
        match lookup owner with
        | some (.defnInfo _) => true
        | _ => false
    | _, _ => false
  | _ => false

private unsafe def check (parents : Array Import) (target : Name) (targets : List Name) : IO Unit := do
  let (data, region) ← readModuleData (← findOLean target)
  try
    withImportModules parents {} 0 fun base => do
      let mut fresh : HashMap Name ConstantInfo := {}
      for info in data.constants do
        if (base.find? info.name).isNone then
          fresh := fresh.insert info.name info
      let lookup := fun n => (fresh.find? n).orElse (fun _ => base.find? n)
      for target in targets do
        unless fresh.contains target do throw (IO.userError s!"missing target {target}")
      let mut checkedDecls : HashMap Name ConstantInfo := {}
      let mut runtime : NameSet := {}
      let mut lifted : Nat := 0
      let mut specialized : Nat := 0
      for (name, info) in fresh.toList do
        if let .axiomInfo _ := info then
          unless info.isUnsafe do throw (IO.userError s!"unexpected project axiom {name}")
          if compilerLambda lookup name then lifted := lifted+1
          else if compilerFinsetSpec lookup name then specialized := specialized+1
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
      IO.println s!"Kernel replay accepted {checkedDecls.toList.length} declarations for {target} over its direct imports."
  finally
    region.free

unsafe def main : IO Unit := do
  initSearchPath (← findSysroot)
  check #[{module := `Sumner_ForkSites}, {module := `Sumner_LabelledStars}] `Sumner_ThreeFork [`SumnerLocal.ThreeArmBounds.Pivot.ThreeFork.inside, `SumnerLocal.ThreeArmBounds.Pivot.ThreeFork.little]
  check #[{module := `Sumner_ThreeFork}] `Sumner_ForkRange [`SumnerLocal.ThreeArmBounds.Pivot.ThreeFork.tail]
  check #[{module := `Sumner_ThreeFork}] `Sumner_ForkLabels [`SumnerLocal.ThreeArmBounds.Pivot.ThreeFork.growth, `SumnerLocal.ThreeArmBounds.Pivot.ThreeFork.catalogue_map]
  check #[{module := `Sumner_ThreeFork}] `Sumner_ForkSpare [`SumnerLocal.ThreeArmBounds.Pivot.ThreeFork.spare, `SumnerLocal.ThreeArmBounds.Pivot.ThreeFork.fixed_pivot_obstruction]
  check #[{module := `Sumner_ForkGroup00}, {module := `Sumner_ForkGroup01}, {module := `Sumner_ForkGroup02}, {module := `Sumner_ForkGroup03}, {module := `Sumner_ForkGroup04}, {module := `Sumner_ForkGroup05}, {module := `Sumner_ForkGroup06}, {module := `Sumner_ForkGroup07}, {module := `Sumner_ForkGroup08}, {module := `Sumner_ForkGroup09}, {module := `Sumner_ForkGroup10}, {module := `Sumner_ForkGroup11}, {module := `Sumner_ForkGroup12}, {module := `Sumner_ForkGroup13}, {module := `Sumner_ForkGroup14}, {module := `Sumner_ForkGroup15}, {module := `Sumner_ForkGroup16}, {module := `Sumner_ForkGroup17}] `Sumner_ForkBoundary [`SumnerLocal.ThreeArmBounds.Pivot.ForkBoundary.boundary, `SumnerLocal.ThreeArmBounds.Pivot.ForkBoundary.all_counts]

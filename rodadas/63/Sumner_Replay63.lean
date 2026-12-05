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
  check #[{module := `Sumner_PendantLabels}] `Sumner_MarkedRootLink [`SumnerLocal.ThreeArmBounds.Pivot.RootBridge.common_root, `SumnerLocal.ThreeArmBounds.Pivot.RootBridge.doubled, `SumnerLocal.ThreeArmBounds.Pivot.RootBridge.one_branch]
  check #[{module := `Sumner_MarkedRootLink}, {module := `Sumner_SingleCatalog}] `Sumner_MarkedCases [`SumnerLocal.ThreeArmBounds.Pivot.MarkedBranches.case0, `SumnerLocal.ThreeArmBounds.Pivot.MarkedBranches.case15]
  check #[{module := `Sumner_EqualScore}] `Sumner_RootedPairs00 [`SumnerLocal.ThreeArmBounds.Pivot.RootedPairs00.case0, `SumnerLocal.ThreeArmBounds.Pivot.RootedPairs00.case1, `SumnerLocal.ThreeArmBounds.Pivot.RootedPairs00.case2, `SumnerLocal.ThreeArmBounds.Pivot.RootedPairs00.case3, `SumnerLocal.ThreeArmBounds.Pivot.RootedPairs00.case4, `SumnerLocal.ThreeArmBounds.Pivot.RootedPairs00.case5, `SumnerLocal.ThreeArmBounds.Pivot.RootedPairs00.case6, `SumnerLocal.ThreeArmBounds.Pivot.RootedPairs00.case7, `SumnerLocal.ThreeArmBounds.Pivot.RootedPairs00.case8, `SumnerLocal.ThreeArmBounds.Pivot.RootedPairs00.case9, `SumnerLocal.ThreeArmBounds.Pivot.RootedPairs00.case10, `SumnerLocal.ThreeArmBounds.Pivot.RootedPairs00.case11, `SumnerLocal.ThreeArmBounds.Pivot.RootedPairs00.case12, `SumnerLocal.ThreeArmBounds.Pivot.RootedPairs00.case13, `SumnerLocal.ThreeArmBounds.Pivot.RootedPairs00.case14, `SumnerLocal.ThreeArmBounds.Pivot.RootedPairs00.case15]
  check #[{module := `Sumner_EqualScore}] `Sumner_RootedPairs01 [`SumnerLocal.ThreeArmBounds.Pivot.RootedPairs01.case16, `SumnerLocal.ThreeArmBounds.Pivot.RootedPairs01.case17, `SumnerLocal.ThreeArmBounds.Pivot.RootedPairs01.case18, `SumnerLocal.ThreeArmBounds.Pivot.RootedPairs01.case19, `SumnerLocal.ThreeArmBounds.Pivot.RootedPairs01.case20, `SumnerLocal.ThreeArmBounds.Pivot.RootedPairs01.case21, `SumnerLocal.ThreeArmBounds.Pivot.RootedPairs01.case22, `SumnerLocal.ThreeArmBounds.Pivot.RootedPairs01.case23, `SumnerLocal.ThreeArmBounds.Pivot.RootedPairs01.case24, `SumnerLocal.ThreeArmBounds.Pivot.RootedPairs01.case25, `SumnerLocal.ThreeArmBounds.Pivot.RootedPairs01.case26, `SumnerLocal.ThreeArmBounds.Pivot.RootedPairs01.case27, `SumnerLocal.ThreeArmBounds.Pivot.RootedPairs01.case28, `SumnerLocal.ThreeArmBounds.Pivot.RootedPairs01.case29, `SumnerLocal.ThreeArmBounds.Pivot.RootedPairs01.case30, `SumnerLocal.ThreeArmBounds.Pivot.RootedPairs01.case31]
  check #[{module := `Sumner_EqualScore}] `Sumner_RootedPairs02 [`SumnerLocal.ThreeArmBounds.Pivot.RootedPairs02.case32, `SumnerLocal.ThreeArmBounds.Pivot.RootedPairs02.case33, `SumnerLocal.ThreeArmBounds.Pivot.RootedPairs02.case34, `SumnerLocal.ThreeArmBounds.Pivot.RootedPairs02.case35, `SumnerLocal.ThreeArmBounds.Pivot.RootedPairs02.case36, `SumnerLocal.ThreeArmBounds.Pivot.RootedPairs02.case37, `SumnerLocal.ThreeArmBounds.Pivot.RootedPairs02.case38, `SumnerLocal.ThreeArmBounds.Pivot.RootedPairs02.case39, `SumnerLocal.ThreeArmBounds.Pivot.RootedPairs02.case40, `SumnerLocal.ThreeArmBounds.Pivot.RootedPairs02.case41, `SumnerLocal.ThreeArmBounds.Pivot.RootedPairs02.case42, `SumnerLocal.ThreeArmBounds.Pivot.RootedPairs02.case43, `SumnerLocal.ThreeArmBounds.Pivot.RootedPairs02.case44, `SumnerLocal.ThreeArmBounds.Pivot.RootedPairs02.case45, `SumnerLocal.ThreeArmBounds.Pivot.RootedPairs02.case46, `SumnerLocal.ThreeArmBounds.Pivot.RootedPairs02.case47]
  check #[{module := `Sumner_EqualScore}] `Sumner_RootedPairs03 [`SumnerLocal.ThreeArmBounds.Pivot.RootedPairs03.case48, `SumnerLocal.ThreeArmBounds.Pivot.RootedPairs03.case49, `SumnerLocal.ThreeArmBounds.Pivot.RootedPairs03.case50, `SumnerLocal.ThreeArmBounds.Pivot.RootedPairs03.case51, `SumnerLocal.ThreeArmBounds.Pivot.RootedPairs03.case52, `SumnerLocal.ThreeArmBounds.Pivot.RootedPairs03.case53, `SumnerLocal.ThreeArmBounds.Pivot.RootedPairs03.case54, `SumnerLocal.ThreeArmBounds.Pivot.RootedPairs03.case55, `SumnerLocal.ThreeArmBounds.Pivot.RootedPairs03.case56, `SumnerLocal.ThreeArmBounds.Pivot.RootedPairs03.case57, `SumnerLocal.ThreeArmBounds.Pivot.RootedPairs03.case58, `SumnerLocal.ThreeArmBounds.Pivot.RootedPairs03.case59, `SumnerLocal.ThreeArmBounds.Pivot.RootedPairs03.case60, `SumnerLocal.ThreeArmBounds.Pivot.RootedPairs03.case61, `SumnerLocal.ThreeArmBounds.Pivot.RootedPairs03.case62, `SumnerLocal.ThreeArmBounds.Pivot.RootedPairs03.case63]
  check #[{module := `Sumner_EqualScore}] `Sumner_RootedPairs04 [`SumnerLocal.ThreeArmBounds.Pivot.RootedPairs04.case64, `SumnerLocal.ThreeArmBounds.Pivot.RootedPairs04.case65, `SumnerLocal.ThreeArmBounds.Pivot.RootedPairs04.case66, `SumnerLocal.ThreeArmBounds.Pivot.RootedPairs04.case67, `SumnerLocal.ThreeArmBounds.Pivot.RootedPairs04.case68, `SumnerLocal.ThreeArmBounds.Pivot.RootedPairs04.case69, `SumnerLocal.ThreeArmBounds.Pivot.RootedPairs04.case70, `SumnerLocal.ThreeArmBounds.Pivot.RootedPairs04.case71, `SumnerLocal.ThreeArmBounds.Pivot.RootedPairs04.case72, `SumnerLocal.ThreeArmBounds.Pivot.RootedPairs04.case73, `SumnerLocal.ThreeArmBounds.Pivot.RootedPairs04.case74, `SumnerLocal.ThreeArmBounds.Pivot.RootedPairs04.case75, `SumnerLocal.ThreeArmBounds.Pivot.RootedPairs04.case76, `SumnerLocal.ThreeArmBounds.Pivot.RootedPairs04.case77, `SumnerLocal.ThreeArmBounds.Pivot.RootedPairs04.case78]
  check #[{module := `Sumner_RootedPairs00}, {module := `Sumner_RootedPairs01}, {module := `Sumner_RootedPairs02}, {module := `Sumner_RootedPairs03}, {module := `Sumner_RootedPairs04}, {module := `Sumner_MarkedCases}] `Sumner_RootedPairs [`SumnerLocal.ThreeArmBounds.Pivot.RootedPairs.all_79]

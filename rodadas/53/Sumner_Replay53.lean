import Lean.Replay
import Lean

/-! Recheck all new declarations and their project dependencies against mathlib. -/
open Lean

private def compilerAux : Name → Bool
  | .str _ tail => tail == "_cstage1" || tail == "_cstage2" || tail == "_unsafe_rec" ||
      tail.startsWith "_spec_" || tail.startsWith "_elambda_"
  | _ => false

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let base ← importModules #[{module := `Mathlib.Algebra.Order.BigOperators.Group.Finset},
    {module := `Mathlib.Algebra.BigOperators.Ring},
    {module := `Mathlib.Data.Fintype.Card},
    {module := `Mathlib.Data.Fintype.Sum},
    {module := `Mathlib.Data.Fintype.Option},
    {module := `Mathlib.Tactic.Linarith},
    {module := `Mathlib.Combinatorics.Hall.Finite}] {}
  let built ← importModules #[{module := `Sumner_PortRegularAll}] {}
  let mut fresh : HashMap Name ConstantInfo := {}
  for (name, info) in built.constants.toList do
    if (base.find? name).isNone then
      fresh := fresh.insert name info
  for target in [
    `SumnerLocal.ThreeArmBounds.AdaptiveReserve.PortOrder.rooted_core,
    `SumnerLocal.ThreeArmBounds.AdaptiveReserve.PortOrder.two_leaf_space,
    `SumnerLocal.ThreeArmBounds.AdaptiveReserve.PortOrder.labelled_leaves,
    `SumnerLocal.ThreeArmBounds.Pivot.PortBatch.all_universal,
    `SumnerLocal.ThreeArmBounds.Pivot.PortBatch.all_marked,
    `SumnerLocal.ThreeArmBounds.Pivot.PortBatch.all_near_regular,
    `SumnerLocal.ThreeArmBounds.Pivot.PortBatch.case013945478,
    `SumnerLocal.ThreeArmBounds.Pivot.PortBatch.case013956359,
    `SumnerLocal.ThreeArmBounds.Pivot.PortBatch.case016043136,
    `SumnerLocal.ThreeArmBounds.Pivot.PortBatch.case016043139,
    `SumnerLocal.ThreeArmBounds.Pivot.PortBatch.case025938378,
    `SumnerLocal.ThreeArmBounds.Pivot.PortBatch.case028385210,
    `SumnerLocal.ThreeArmBounds.Pivot.PortBatch.case028385211,
    `SumnerLocal.ThreeArmBounds.Pivot.PortBatch.case028385212,
    `SumnerLocal.ThreeArmBounds.Pivot.PortBatch.case028385219,
    `SumnerLocal.ThreeArmBounds.Pivot.PortBatch.case028385220,
    `SumnerLocal.ThreeArmBounds.Pivot.PortBatch.case028385221,
    `SumnerLocal.ThreeArmBounds.Pivot.PortBatch.case028385228,
    `SumnerLocal.ThreeArmBounds.Pivot.PortBatch.case028385229,
    `SumnerLocal.ThreeArmBounds.Pivot.PortBatch.case028385236,
    `SumnerLocal.ThreeArmBounds.Pivot.PortBatch.case028387620,
    `SumnerLocal.ThreeArmBounds.Pivot.PortBatch.case028387621,
    `SumnerLocal.ThreeArmBounds.Pivot.PortBatch.case028387622,
    `SumnerLocal.ThreeArmBounds.Pivot.PortBatch.case028388366,
    `SumnerLocal.ThreeArmBounds.Pivot.PortBatch.case028388367,
    `SumnerLocal.ThreeArmBounds.Pivot.PortBatch.case028388368,
    `SumnerLocal.ThreeArmBounds.Pivot.PortBatch.case117865175,
    `SumnerLocal.ThreeArmBounds.Pivot.PortBatch.case124415525,
    `SumnerLocal.ThreeArmBounds.Pivot.PortBatch.case124415537,
    `SumnerLocal.ThreeArmBounds.Pivot.PortBatch.case124415561,
    `SumnerLocal.ThreeArmBounds.Pivot.PortBatch.case125393888,
    `SumnerLocal.ThreeArmBounds.Pivot.PortBatch.case125393889,
    `SumnerLocal.ThreeArmBounds.Pivot.PortBatch.case125393898,
    `SumnerLocal.ThreeArmBounds.Pivot.PortBatch.case125394024,
    `SumnerLocal.ThreeArmBounds.Pivot.PortBatch.case125394025,
    `SumnerLocal.ThreeArmBounds.Pivot.PortBatch.case125394034,
    `SumnerLocal.ThreeArmBounds.Pivot.PortBatch.case125394296,
    `SumnerLocal.ThreeArmBounds.Pivot.PortBatch.case125394297,
    `SumnerLocal.ThreeArmBounds.Pivot.PortBatch.case125394306,
    `SumnerLocal.ThreeArmBounds.Pivot.PortBatch.case125432633,
    `SumnerLocal.ThreeArmBounds.Pivot.PortBatch.case125432669,
    `SumnerLocal.ThreeArmBounds.Pivot.PortBatch.case206679362,
    `SumnerLocal.ThreeArmBounds.Pivot.PortBatch.case206683162,
    `SumnerLocal.ThreeArmBounds.Pivot.PortBatch.case214468140,
    `SumnerLocal.ThreeArmBounds.Pivot.PortBatch.case215010824,
    `SumnerLocal.ThreeArmBounds.Pivot.PortBatch.case215011848,
    `SumnerLocal.ThreeArmBounds.Pivot.PortBatch.case215330812,
    `SumnerLocal.ThreeArmBounds.Pivot.PortBatch.case215330815,
    `SumnerLocal.ThreeArmBounds.Pivot.PortBatch.case223998902,
    `SumnerLocal.ThreeArmBounds.Pivot.PortBatch.case224619413,
    `SumnerLocal.ThreeArmBounds.Pivot.PortBatch.case224619416,
    `SumnerLocal.ThreeArmBounds.Pivot.PortBatch.case224681309,
    `SumnerLocal.ThreeArmBounds.Pivot.PortBatch.case224681313,
    `SumnerLocal.ThreeArmBounds.Pivot.PortBatch.case303733016,
    `SumnerLocal.ThreeArmBounds.Pivot.PortBatch.case303733019,
    `SumnerLocal.ThreeArmBounds.Pivot.PortBatch.case313765118,
    `SumnerLocal.ThreeArmBounds.Pivot.PortBatch.case313775104,
    `SumnerLocal.ThreeArmBounds.Pivot.PortBatch.case314065084,
    `SumnerLocal.ThreeArmBounds.Pivot.PortBatch.case314128340,
    `SumnerLocal.ThreeArmBounds.Pivot.PortBatch.case314131412,
    `SumnerLocal.ThreeArmBounds.Pivot.PortBatch.case314892748,
    `SumnerLocal.ThreeArmBounds.Pivot.PortBatch.case318015378,
    `SumnerLocal.ThreeArmBounds.Pivot.PortBatch.case320019001,
    `SumnerLocal.ThreeArmBounds.Pivot.PortBatch.case320019028,
    `SumnerLocal.ThreeArmBounds.Pivot.PortBatch.case320019029,
    `SumnerLocal.ThreeArmBounds.Pivot.PortBatch.case320113264,
    `SumnerLocal.ThreeArmBounds.Pivot.PortBatch.case320113268,
    `SumnerLocal.ThreeArmBounds.Pivot.PortBatch.case320113304,
    `SumnerLocal.ThreeArmBounds.Pivot.PortBatch.case320113308,
    `SumnerLocal.ThreeArmBounds.Pivot.PortBatch.case324186650,
    `SumnerLocal.ThreeArmBounds.Pivot.PortBatch.case326495930,
    `SumnerLocal.ThreeArmBounds.Pivot.PortBatch.case326495956,
    `SumnerLocal.ThreeArmBounds.Pivot.PortBatch.case326495960,
    `SumnerLocal.ThreeArmBounds.Pivot.PortBatch.case327143148,
    `SumnerLocal.ThreeArmBounds.Pivot.PortBatch.case329254634,
    `SumnerLocal.ThreeArmBounds.Pivot.PortBatch.case329254946,
    `SumnerLocal.ThreeArmBounds.Pivot.PortBatch.case329254970,
    `SumnerLocal.ThreeArmBounds.Pivot.PortBatch.case329255004] do
    unless fresh.contains target do throw (IO.userError s!"missing target {target}")
  let mut checkedDecls : HashMap Name ConstantInfo := {}
  let mut runtime : NameSet := {}
  for (name, info) in fresh.toList do
    if let .axiomInfo _ := info then throw (IO.userError s!"unexpected project axiom {name}")
    if info.isUnsafe || info.isPartial then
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
  IO.println s!"Kernel replay succeeded for {checkedDecls.toList.length} declarations in the round-53 dependency closure."
  IO.println s!"Compiler-only auxiliaries excluded: {runtime.toList.length}. No checked declaration depends on them."

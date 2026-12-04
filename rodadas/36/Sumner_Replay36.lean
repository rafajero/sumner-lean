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
    {module := `Mathlib.Tactic.Linarith}] {}
  let built ← importModules #[{module := `Sumner_PivotLabels}, {module := `Sumner_BalancedPivot}] {}
  let mut fresh : HashMap Name ConstantInfo := {}
  for (name, info) in built.constants.toList do
    if (base.find? name).isNone then
      fresh := fresh.insert name info
  for target in [
    `SumnerLocal.ThreeArmBounds.Pivot.search_of_admissible,
    `SumnerLocal.ThreeArmBounds.Pivot.by_search,
    `SumnerLocal.ThreeArmBounds.Pivot.by_window,
    `SumnerLocal.ThreeArmBounds.Pivot.line,
    `SumnerLocal.ThreeArmBounds.Pivot.linear,
    `SumnerLocal.ThreeArmBounds.Pivot.combine_pieces,
    `SumnerLocal.ThreeArmBounds.Pivot.labelled_rule,
    `SumnerLocal.ThreeArmBounds.SubdividedStar.even_score,
    `SumnerLocal.ThreeArmBounds.SubdividedStar.equal_sides,
    `SumnerLocal.ThreeArmBounds.Pivot.Ledger.seven_in_nine,
    `SumnerLocal.ThreeArmBounds.Pivot.Ledger.four_in_sixteen,
    `SumnerLocal.ThreeArmBounds.Pivot.Ledger.case01,
    `SumnerLocal.ThreeArmBounds.Pivot.Ledger.case02,
    `SumnerLocal.ThreeArmBounds.Pivot.Ledger.case03,
    `SumnerLocal.ThreeArmBounds.Pivot.Ledger.case04,
    `SumnerLocal.ThreeArmBounds.Pivot.Ledger.case05,
    `SumnerLocal.ThreeArmBounds.Pivot.Ledger.case06,
    `SumnerLocal.ThreeArmBounds.Pivot.Ledger.case07,
    `SumnerLocal.ThreeArmBounds.Pivot.Ledger.case08,
    `SumnerLocal.ThreeArmBounds.Pivot.Ledger.case09,
    `SumnerLocal.ThreeArmBounds.Pivot.Ledger.case10,
    `SumnerLocal.ThreeArmBounds.Pivot.Ledger.case11,
    `SumnerLocal.ThreeArmBounds.Pivot.Ledger.case12,
    `SumnerLocal.ThreeArmBounds.Pivot.Ledger.case13,
    `SumnerLocal.ThreeArmBounds.Pivot.Ledger.case14,
    `SumnerLocal.ThreeArmBounds.Pivot.Ledger.case15,
    `SumnerLocal.ThreeArmBounds.Pivot.Ledger.case16,
    `SumnerLocal.ThreeArmBounds.Pivot.Ledger.case17,
    `SumnerLocal.ThreeArmBounds.Pivot.Ledger.case18,
    `SumnerLocal.ThreeArmBounds.Pivot.Ledger.case19,
    `SumnerLocal.ThreeArmBounds.Pivot.Ledger.case20,
    `SumnerLocal.ThreeArmBounds.Pivot.Ledger.case21,
    `SumnerLocal.ThreeArmBounds.Pivot.Ledger.case22,
    `SumnerLocal.ThreeArmBounds.Pivot.Ledger.case23,
    `SumnerLocal.ThreeArmBounds.Pivot.Ledger.case24,
    `SumnerLocal.ThreeArmBounds.Pivot.Ledger.case25,
    `SumnerLocal.ThreeArmBounds.Pivot.Ledger.case26,
    `SumnerLocal.ThreeArmBounds.Pivot.Ledger.case27,
    `SumnerLocal.ThreeArmBounds.Pivot.Ledger.case28,
    `SumnerLocal.ThreeArmBounds.Pivot.Ledger.case29,
    `SumnerLocal.ThreeArmBounds.Pivot.Ledger.case30,
    `SumnerLocal.ThreeArmBounds.Pivot.Ledger.case31,
    `SumnerLocal.ThreeArmBounds.Pivot.Ledger.case32,
    `SumnerLocal.ThreeArmBounds.Pivot.Ledger.case33,
    `SumnerLocal.ThreeArmBounds.Pivot.Ledger.case34,
    `SumnerLocal.ThreeArmBounds.Pivot.Ledger.case35,
    `SumnerLocal.ThreeArmBounds.Pivot.Ledger.case36,
    `SumnerLocal.ThreeArmBounds.Pivot.Ledger.case37,
    `SumnerLocal.ThreeArmBounds.Pivot.Ledger.case38] do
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
  IO.println s!"Kernel replay succeeded for {checkedDecls.toList.length} declarations in the round-36 dependency closure."
  IO.println s!"Compiler-only auxiliaries excluded: {runtime.toList.length}. No checked declaration depends on them."

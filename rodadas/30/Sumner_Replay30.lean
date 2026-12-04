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
    {module := `Mathlib.Tactic.Linarith}] {}
  let built ← importModules #[{module := `Sumner_InputTree}, {module := `Sumner_StarLabels}] {}
  let mut fresh : HashMap Name ConstantInfo := {}
  for (name, info) in built.constants.toList do
    if (base.find? name).isNone then
      fresh := fresh.insert name info
  for target in [
    `SumnerLocal.ThreeArmBounds.Plan.fromParent,
    `SumnerLocal.ThreeArmBounds.SignedTree.head_info,
    `SumnerLocal.ThreeArmBounds.SignedTree.part_child,
    `SumnerLocal.ThreeArmBounds.Plan.unary_tips,
    `SumnerLocal.ThreeArmBounds.SignedTree.path_tips,
    `SumnerLocal.ThreeArmBounds.Plan.embed_packets,
    `SumnerLocal.ThreeArmBounds.SignedTree.Padding.siblings,
    `SumnerLocal.ThreeArmBounds.SignedTree.Padding.permutable,
    `SumnerLocal.ThreeArmBounds.SignedTree.Padding.embed_original,
    `SumnerLocal.ThreeArmBounds.SignedTree.Padding.internal,
    `SumnerLocal.ThreeArmBounds.SignedTree.Padding.tip_count,
    `SumnerLocal.ThreeArmBounds.SignedTree.Padding.fits_sumner_iff,
    `SumnerLocal.ThreeArmBounds.SignedTree.Padding.at_sumner,
    `SumnerLocal.ThreeArmBounds.SignedTree.sameVertices,
    `SumnerLocal.ThreeArmBounds.SignedTree.paths_sumner,
    `SumnerLocal.ThreeArmBounds.Plan.fork_tips,
    `SumnerLocal.ThreeArmBounds.SignedTree.one_capacity,
    `SumnerLocal.ThreeArmBounds.SignedTree.one_budget_iff,
    `SumnerLocal.ThreeArmBounds.SignedTree.one_fork_sumner,
    `SumnerLocal.ThreeArmBounds.Rooting.arcs_iff,
    `SumnerLocal.ThreeArmBounds.Rooting.paths_on,
    `SumnerLocal.ThreeArmBounds.Rooting.by_reversal,
    `SumnerLocal.ThreeArmBounds.DoubleStar.upper,
    `SumnerLocal.ThreeArmBounds.DoubleStar.paley_law,
    `SumnerLocal.ThreeArmBounds.DoubleStar.three_slots,
    `SumnerLocal.ThreeArmBounds.DoubleStar.seven_fails,
    `SumnerLocal.ThreeArmBounds.DoubleStar.exact_eight,
    `SumnerLocal.ThreeArmBounds.DoubleStar.order,
    `SumnerLocal.ThreeArmBounds.DoubleStar.labelled_iff,
    `SumnerLocal.ThreeArmBounds.DoubleStar.exact_labelled] do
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
  IO.println s!"Kernel replay succeeded for {checkedDecls.toList.length} declarations in the round-30 dependency closure."
  IO.println s!"Compiler-only auxiliaries excluded: {runtime.toList.length}. No checked declaration depends on them."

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
  let base ← importModules #[{module := `Sumner_HallExample85}, {module := `Sumner_Family83}] {}
  let built ← importModules #[{module := `Sumner_SevenParents86}] {}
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
    `SumnerLocal.ThreeArmBounds.Pivot.Round86.extend_at,
    `SumnerLocal.ThreeArmBounds.Pivot.Round86.extend_here,
    `SumnerLocal.ThreeArmBounds.Pivot.Round86.marked_card,
    `SumnerLocal.ThreeArmBounds.Pivot.Round86.blocked_iff,
    `SumnerLocal.ThreeArmBounds.Pivot.Round86.fits_of_degree,
    `SumnerLocal.ThreeArmBounds.Pivot.Round86.boundary_iff,
    `SumnerLocal.ThreeArmBounds.Pivot.Round86.fits_of_two_marked,
    `SumnerLocal.ThreeArmBounds.Pivot.Round86.relocate_pendant,
    `SumnerLocal.ThreeArmBounds.Pivot.Round86.finish_by_relocation,
    `SumnerLocal.ThreeArmBounds.Pivot.Round86.sibling_move,
    `SumnerLocal.ThreeArmBounds.Pivot.Round86.sibling_boundary,
    `SumnerLocal.ThreeArmBounds.Pivot.Round86.siblings_degree,
    `SumnerLocal.ThreeArmBounds.Pivot.Round86.avoids_of_universal,
    `SumnerLocal.ThreeArmBounds.Pivot.Round86.degree_of_failure,
    `SumnerLocal.ThreeArmBounds.Pivot.Round86.reserved_pair,
    `SumnerLocal.ThreeArmBounds.Pivot.Round86.pair_coverage,
    `SumnerLocal.ThreeArmBounds.Pivot.Round86.coverage_with_siblings,
    `SumnerLocal.ThreeArmBounds.Pivot.Round86.three_successors,
    `SumnerLocal.ThreeArmBounds.Pivot.Round86.seven_of_coverage,
    `SumnerLocal.ThreeArmBounds.Pivot.Round86.finish_of_six,
    `SumnerLocal.ThreeArmBounds.Pivot.Round86.opposite_true,
    `SumnerLocal.ThreeArmBounds.Pivot.Round86.PairExample.k_two,
    `SumnerLocal.ThreeArmBounds.Pivot.Round86.PairExample.pruned26,
    `SumnerLocal.ThreeArmBounds.Pivot.Round86.PairExample.separating_pair,
    `SumnerLocal.ThreeArmBounds.Pivot.Round86.PairExample.from_pair,
    `SumnerLocal.ThreeArmBounds.Pivot.Round86.SevenParents.host_profile,
    `SumnerLocal.ThreeArmBounds.Pivot.Round86.SevenParents.robust,
    `SumnerLocal.ThreeArmBounds.Pivot.Round86.SevenParents.high_sites,
    `SumnerLocal.ThreeArmBounds.Pivot.Round86.SevenParents.blocked,
    `SumnerLocal.ThreeArmBounds.Pivot.Round86.SevenParents.every_pair,
    `SumnerLocal.ThreeArmBounds.Pivot.Round86.SevenParents.eligible_seven,
    `SumnerLocal.ThreeArmBounds.Pivot.Round86.SevenParents.original_embeds] do
    unless declarations.contains target do throw (IO.userError s!"target missing: {target}")
  IO.println s!"Kernel replay succeeded for {declarations.toList.length} declarations in the round-86 modules."
  IO.println s!"Compiler-only auxiliaries excluded: {runtime.toList.length}. No checked declaration depends on them."

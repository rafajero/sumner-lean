import Lean.Replay
import Lean

/-! Recheck all new declarations and their project dependencies against mathlib. -/
open Lean

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let base ← importModules #[{module := `Mathlib.Algebra.Order.BigOperators.Group.Finset},
    {module := `Mathlib.Algebra.BigOperators.Ring},
    {module := `Mathlib.Data.Fintype.Card},
    {module := `Mathlib.Data.Fintype.Sum},
    {module := `Mathlib.Tactic.Linarith}] {}
  let built ← importModules #[{module := `Sumner_SpineTrace}, {module := `Sumner_RunSharp}] {}
  let mut fresh : HashMap Name ConstantInfo := {}
  for (name, info) in built.constants.toList do
    if (base.find? name).isNone then
      fresh := fresh.insert name info
  for target in [
    `SumnerLocal.MixedBrooms.Attachment.Turn.Labels.Adaptive.two_marks,
    `SumnerLocal.MixedBrooms.Attachment.Turn.Labels.Adaptive.trim,
    `SumnerLocal.MixedBrooms.Attachment.Turn.Labels.Adaptive.trimmed_guarantee,
    `SumnerLocal.MixedBrooms.Attachment.Turn.Labels.Adaptive.block,
    `SumnerLocal.MixedBrooms.Attachment.Turn.Labels.Adaptive.letters_count,
    `SumnerLocal.MixedBrooms.Attachment.Turn.Labels.Adaptive.block_count,
    `SumnerLocal.MixedBrooms.Attachment.Turn.Labels.Adaptive.cover,
    `SumnerLocal.MixedBrooms.Attachment.Turn.Labels.Adaptive.marked_blocks,
    `SumnerLocal.MixedBrooms.Attachment.Turn.Labels.Adaptive.vertex_count,
    `SumnerLocal.MixedBrooms.Attachment.Turn.Labels.Adaptive.spine_sumner,
    `SumnerLocal.MixedBrooms.Attachment.Turn.Labels.Adaptive.arbitrary_word,
    `SumnerLocal.MixedBrooms.Attachment.Turn.Labels.Adaptive.special_bend,
    `SumnerLocal.MixedBrooms.Attachment.Turn.Labels.Adaptive.seventeen_in_twentyfour,
    `SumnerLocal.MixedBrooms.Attachment.Turn.Labels.Adaptive.reads_blocks,
    `SumnerLocal.MixedBrooms.Attachment.Turn.Labels.Adaptive.explicit_word] do
    unless fresh.contains target do throw (IO.userError s!"missing target {target}")
  for (_, info) in fresh.toList do
    if let .axiomInfo _ := info then throw (IO.userError s!"unexpected project axiom {info.name}")
    if info.isUnsafe || info.isPartial then throw (IO.userError s!"unexpected unsafe or partial declaration {info.name}")
  let checked ← base.replay fresh
  for (name, info) in fresh.toList do
    if !info.isUnsafe && !info.isPartial && (checked.find? name).isNone then
      throw (IO.userError s!"declaration missing after replay: {name}")
  IO.println s!"Kernel replay succeeded ({fresh.toList.length} declarations across rounds 9, 13, 14, 15, 16, 17, 18, 19 and 20)."

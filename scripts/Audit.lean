module

import all SamplingMeans
import all CenteredComparison
import all CenteredWords
import all DegreeBounds
import all SamplingExpansion
import all DistinctExpansion
import all LearningRate
import all QuadraticEnergy
import all SimplexObstruction
import all SharpRadius
import all SquareRootBoundary
import all Solution
import Lean.Util.CollectAxioms

open Lean

/-! Audit every declaration in the proof modules, including private helpers. -/
run_cmd do
  let env ← getEnv
  let modules := env.allImportedModuleNames
  if modules.contains `Challenge then
    throwError "The solution imports the challenge specifications"
  let sources := #[`SamplingMeans, `CenteredComparison, `CenteredWords, `DegreeBounds, `SamplingExpansion, `DistinctExpansion, `QuadraticEnergy, `LearningRate, `SimplexObstruction, `SharpRadius,
    `SquareRootBoundary, `Solution]
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let mut count : Nat := 0
  for (name, _) in env.constants.toList do
    if let some idx := env.getModuleIdxFor? name then
      if sources.contains modules[idx.toNat]! then
        for ax in ← collectAxioms name do
          unless allowed.contains ax do throwError "{name} depends on {ax}"
        count := count + 1
  if count == 0 then throwError "Empty declaration audit"
  logInfo m!"Checked {count} declarations for nonstandard axioms."

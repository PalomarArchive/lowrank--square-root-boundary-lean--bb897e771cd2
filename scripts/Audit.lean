module

import all SamplingMeans
import all CenteredComparison
import all DistinctExpansion
import all SamplingExpansion
import all MarkedExpansion
import all GapCounting
import all WordFactors
import all CenteredWords
import all QuadraticEnergy
import all RayleighBounds
import all EndpointEstimate
import all QuadraticTerm
import all DegreeBounds
import all RelativeRemainder
import all LearningRate
import all SimplexObstruction
import all SharpRadius
import all SamplingComparison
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
  let sources := #[
    `SamplingMeans, `CenteredComparison, `DistinctExpansion, `SamplingExpansion,
    `MarkedExpansion, `GapCounting, `WordFactors, `CenteredWords,
    `QuadraticEnergy, `RayleighBounds, `EndpointEstimate, `QuadraticTerm,
    `DegreeBounds, `RelativeRemainder, `LearningRate, `SimplexObstruction,
    `SharpRadius, `SamplingComparison, `SquareRootBoundary, `Solution]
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

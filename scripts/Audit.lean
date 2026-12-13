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
import all FullPassVariance
import all FullPassCosine
import all FullPassGaussian
import all FullPassMoments
import all FullPassEvolution
import all FullPassDrift
import all FullPassCycles
import all FullPassHeat
import all FullPassDuhamel
import all FullPassCoercivity
import all FullPassLimit
import all FullPassUndamped
import all FullPassEvenDegrees
import all FullPassCenteredCoefficients
import all FullPassMultiplicity
import all FullPassGaussianExpansion
import all FullPassCollisionMass
import all FullPassCoefficientError
import all FullPassFlatCorrection
import all FullPassScalarMean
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
    `SharpRadius, `SamplingComparison, `FullPassVariance, `FullPassCosine, `FullPassGaussian,
    `FullPassMoments, `FullPassEvolution, `FullPassDrift, `FullPassCycles,
    `FullPassDuhamel, `FullPassHeat, `FullPassCoercivity, `FullPassLimit, `FullPassUndamped, `FullPassEvenDegrees,
    `FullPassCenteredCoefficients, `FullPassMultiplicity, `FullPassGaussianExpansion,
    `FullPassCollisionMass, `FullPassCoefficientError, `FullPassFlatCorrection, `FullPassScalarMean,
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

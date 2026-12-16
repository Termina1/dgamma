module DGamma.CP5L3R37ProposedInput

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5L3R37BilateralBirths
import DGamma.CP5L3R37BilateralControls
import Decidable.Equality

%default total
%unbound_implicits off

||| Research-only extra input at exactly the production CP3 coordinates.
||| Neither conjunct changes the historical map or the fixed raw endpoint map.
public export
record L3R37ProposedInput
  {name, key, world, error : Type} {value : key -> Type}
  {initial, endL, endR : SystemState name key value world error}
  {nameEq : DecEq name} {keyEq : DecEq key}
  {left : Transitions initial endL} {right : Transitions initial endR}
  (inputs : SameOrchestrationModuloGenerated nameEq keyEq left right) where
  constructor MkL3R37ProposedInput
  0 exactBirths : L3R37BilateralBirths inputs
  0 stampedControls : L3R37BilateralControls nameEq left right (generatedGenerationBijection inputs)

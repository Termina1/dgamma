module DGamma.CP5L3R67AtClosingBirths

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R23ClosingCut
import DGamma.CP5L3R67SelectedBirths
import Decidable.Equality

%default total
%unbound_implicits off

||| Only two checked closing cuts at the exact selected birth sites can
||| trigger this equation. There is no demand on retained or obsolete rows.
public export
0 L3R67AtClosingBirths :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {initial, endL, endR : SystemState name key value world error} ->
  {tapeL : Transitions initial endL} -> {tapeR : Transitions initial endR} ->
  {inputs : SameOrchestrationModuloGenerated nameEq keyEq tapeL tapeR} ->
  {actorL, actorR : name} -> L3R67SelectedBirths inputs actorL actorR -> Type
L3R67AtClosingBirths {nameEq} {tapeL} {tapeR} {inputs} {actorL} {actorR} births =
  (cutL : L3R23ClosingCut nameEq tapeL actorL (selectedParentL births)
    (selectedComponent births) (registrationOrdinal (selectedBirthL births))) ->
  (cutR : L3R23ClosingCut nameEq tapeR actorR (selectedParentR births)
    (selectedComponent births) (registrationOrdinal (selectedBirthR births))) ->
  generationForward (generatedGenerationBijection inputs) (activationParentGeneration (deletedActivation (closureAtBirth cutL))) =
    activationParentGeneration (deletedActivation (closureAtBirth cutR))

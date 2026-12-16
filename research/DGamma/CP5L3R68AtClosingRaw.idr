module DGamma.CP5L3R68AtClosingRaw

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R23ClosingCut
import DGamma.CP5L3R67SelectedBirths
import Decidable.Equality

%default total
%unbound_implicits off

||| Restrict a relation on the observed parent keys to the two exact
||| closing sites. This specification has no retained arm.
public export
0 L3R68AtClosingRaw :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {initial, endL, endR : SystemState name key value world error} ->
  {tapeL : Transitions initial endL} -> {tapeR : Transitions initial endR} ->
  {inputs : SameOrchestrationModuloGenerated nameEq keyEq tapeL tapeR} ->
  {actorL, actorR : name} -> L3R67SelectedBirths inputs actorL actorR -> (name -> name -> Type) -> Type
L3R68AtClosingRaw {nameEq} {tapeL} {tapeR} {actorL} {actorR} births relation =
  L3R23ClosingCut nameEq tapeL actorL (selectedParentL births)
    (selectedComponent births) (registrationOrdinal (selectedBirthL births)) ->
  L3R23ClosingCut nameEq tapeR actorR (selectedParentR births)
    (selectedComponent births) (registrationOrdinal (selectedBirthR births)) ->
  relation (selectedParentL births) (selectedParentR births)

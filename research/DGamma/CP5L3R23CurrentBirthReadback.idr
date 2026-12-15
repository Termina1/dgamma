module DGamma.CP5L3R23CurrentBirthReadback

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5CurrentGenerationBirthSpike
import DGamma.CP5RawClosingRankSpike

%default total
%unbound_implicits off

||| Forget the dependent cut to an action-at-ordinal readback, retaining the
||| exact ordinal in the authenticated stamp and the birth's own metadata.
public export
0 l3r23CurrentBirthReadback :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {initial, finalState : SystemState name key value world error} ->
  {tape : Transitions initial finalState} ->
  {child : name} -> {stamp : RegistrationGeneration name} ->
  (birth : CurrentGenerationBirth name key world error value tape child stamp) ->
  rawClosingActionAt name key world error value (generationBirthOrdinal stamp) tape =
    Just (OInsert child (currentBirthParent birth) (currentBirthComponent birth))
l3r23CurrentBirthReadback {name} {key} {world} {error} {value} {tape} {child}
  (MkCurrentGenerationBirth parent component birth stampExact) =
    trans (cong (\at => rawClosingActionAt name key world error value at tape)
      (cong generationBirthOrdinal stampExact))
      (rawClosingActionAtLocated name key world error value tape (OInsert child parent component) birth)

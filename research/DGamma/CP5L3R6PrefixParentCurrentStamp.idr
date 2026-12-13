module DGamma.CP5L3R6PrefixParentCurrentStamp

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5CurrentGenerationBirthSpike
import DGamma.CP5RawClosingRankSpike
import DGamma.CP5RetirementHistorySpike
import DGamma.CP5UniqueRawNameInsertions
import DGamma.Metatheory
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

||| Join the prefix-local parent insertion to its authenticated ORIGINAL
||| current stamp. The stamp's ordinal genuinely precedes the cut, by
||| uniqueness between two located births of this same parent raw name.
export
0 l3r6PrefixParentCurrentStamp :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  {initial, cut, finalState : SystemState name key value world error} ->
  (prior : Transitions initial cut) -> (tail : Transitions cut finalState) ->
  {whole : Transitions initial finalState} ->
  (0 split : appendTransitions prior tail = whole) ->
  (0 unique : UniqueRawNameInsertions name key world error value nameEq keyEq whole) ->
  (parent : name) -> (ancestor : Parent name) ->
  (component : Component key value world error) ->
  (prefixBirth : LocatedActionOccurrence (OInsert parent ancestor component) prior) ->
  (stamp : RegistrationGeneration name) ->
  CurrentGenerationBirth name key world error value whole parent stamp ->
  (stamp = MkRegistrationGeneration parent (locatedActionOrdinal prefixBirth),
   LT (generationBirthOrdinal stamp) (transitionCount prior))
l3r6PrefixParentCurrentStamp {name} {key} {world} {error} {value}
  nameEq keyEq prior tail Refl unique parent ancestor component prefixBirth stamp
  (MkCurrentGenerationBirth currentAncestor currentComponent currentOccurrence currentExact) =
    joined (trans currentExact (cong (MkRegistrationGeneration parent)
      (trans (uniqueInsertionPosition unique parent currentAncestor ancestor currentComponent component currentOccurrence
        (beforeCutOccurrence name key world error value prior tail (OInsert parent ancestor component) prefixBirth))
        (beforeCutOccurrenceOrdinal name key world error value prior tail (OInsert parent ancestor component) prefixBirth))))
  where
    0 joined : (0 exact : stamp = MkRegistrationGeneration parent (locatedActionOrdinal prefixBirth)) ->
      (stamp = MkRegistrationGeneration parent (locatedActionOrdinal prefixBirth),
       LT (generationBirthOrdinal stamp) (transitionCount prior))
    joined exact = (exact, replace {p = \ordinal => LT ordinal (transitionCount prior)}
      (sym (cong generationBirthOrdinal exact))
      (observedActionPositionBound name key world error value prior (locatedActionOrdinal prefixBirth)
        (OInsert parent ancestor component)
        (rawClosingActionAtLocated name key world error value prior (OInsert parent ancestor component) prefixBirth)))

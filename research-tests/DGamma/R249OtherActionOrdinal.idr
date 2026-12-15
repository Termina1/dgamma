module DGamma.R249OtherActionOrdinal

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5O19SurfaceSpike
import DGamma.CP5RawClosingRankSpike
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| Only the two authentically swapped source occurrences can change ordinal.
public export
0 r249OtherActionOrdinal :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} -> {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {initial, pairFirst, pairMiddle, pairFinal, originalFinal : SystemState name key value world error} ->
  {source : Transitions initial originalFinal} -> {earlier : Transitions initial pairFirst} ->
  {left : Transition pairFirst pairMiddle} -> {right : Transition pairMiddle pairFinal} ->
  {tail : Transitions pairFinal originalFinal} ->
  {diamond : LocalRelationalDiamond name key world error value nameEq keyEq left right} ->
  (step : AdjacentSwapResult name key world error value protocol nameEq keyEq source earlier left right tail diamond) ->
  (action : Action name key value world error) ->
  (transitionAction left = action -> Void) -> (transitionAction right = action -> Void) ->
  (hit : LocatedActionOccurrence action (swappedTrace step)) ->
  locatedActionOrdinal (replayActionOrigin (swappedOccurrenceCorrespondence step) hit) = locatedActionOrdinal hit
r249OtherActionOrdinal {name} {key} {world} {error} {value} {source} {earlier} {left} {right} step action notLeft notRight hit =
  check (locatedActionOrdinal hit) _ (operationalOrdinalRelation (swappedOccurrenceFold step) hit)
    (rawClosingActionAtLocated name key world error value source action (replayActionOrigin (swappedOccurrenceCorrespondence step) hit))
  where
    0 check : (targetOrdinal, sourceOrdinal : Nat) ->
      AdjacentSwapOrdinalRelation (transitionCount earlier) targetOrdinal sourceOrdinal ->
      rawClosingActionAt name key world error value sourceOrdinal source = Just action -> sourceOrdinal = targetOrdinal
    check _ _ (AdjacentPrefixOrdinal _) read = Refl
    check _ _ (AdjacentSuffixOrdinal _) read = Refl
    check _ _ AdjacentMovedRightOrdinal read = void (notRight (justInjective (trans (sym rightRead) read)))
      where
        0 rightRead : rawClosingActionAt name key world error value (S (transitionCount earlier)) source = Just (transitionAction right)
        rightRead = trans
          (cong (\ordinal => rawClosingActionAt name key world error value ordinal source) (sym (transitionPrefixLength earlier left)))
          (rawClosingActionAtLocated name key world error value source (transitionAction right) (adjacentRightNodeOccurrence step))
    check _ _ AdjacentMovedLeftOrdinal read = void (notLeft (justInjective (trans (sym
      (rawClosingActionAtLocated name key world error value source (transitionAction left) (adjacentLeftNodeOccurrence step))) read)))

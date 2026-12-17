module DGamma.CP5L3R7ClosedParentChronology

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5ConfluenceDeletionChainSpike
import DGamma.CP5L3R7ClosedRegistrationOrder
import DGamma.CP5L3R7RetainedChronologyBoundary
import DGamma.CP5O20GlobalActivationHistorySpike
import DGamma.CP5RawClosingRankSpike
import DGamma.Metatheory
import Data.List.Elem
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

||| Lock the recovered opening and first close to the accepted scanner word.
||| No retained event of the same raw parent can lie at this cut, or anywhere
||| in its installed interval. Event order means physical birth ordinals.
export
0 l3r7ClosedParentChronology :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (protocol : RegistrationProtocol key value world error) ->
  {initial, finalState : SystemState name key value world error} ->
  (trace : Transitions initial finalState) ->
  (premises : CanonicalizationPremises name key world error value protocol nameEq keyEq trace) ->
  {stamp : RegistrationGeneration name} ->
  (closed : DeletedGenerationClassification name key world error value nameEq trace stamp) ->
  (finalIndex : RegistrationIndexState name) ->
  (events : List (RegistrationEvent name key world error value)) ->
  (0 actual : O20NativeActivationScan nameEq Z emptyRegistrationIndex trace finalIndex events) ->
  (openedAt : Nat ** closedAt : Nat **
    ( LT openedAt (registrationOrdinal (deletedOccurrence closed)),
      LT (registrationOrdinal (deletedOccurrence closed)) closedAt,
      rawClosingActionAt name key world error value openedAt trace = Just (LBegin (deletedParent closed)),
      rawClosingActionAt name key world error value closedAt trace = Just (LUnload (deletedParent closed)),
      (event : RegistrationEvent name key world error value) -> Elem event events ->
        eventParent event = deletedParent closed -> LT closedAt (generationBirthOrdinal (eventChildGeneration event))))
l3r7ClosedParentChronology {name} {key} {world} {error} {value}
  nameEq keyEq protocol trace premises closed finalIndex events actual =
    case l3r7ClosedRegistrationOrder nameEq keyEq protocol trace premises closed of
      (openedAt ** closedAt ** (openBefore, birthBefore, openRead, closeRead)) =>
        (openedAt ** closedAt ** (openBefore, birthBefore, openRead, closeRead,
          \event, member, sameParent => snd
            (l3r7RetainedChronologyBoundary nameEq Z emptyRegistrationIndex trace finalIndex events actual event member)
            closedAt (trans closeRead (cong (\owner => Just (LUnload owner)) (sym sameParent)))))

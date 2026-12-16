module DGamma.CP5L3R7RetainedChronologyBoundary

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5O20GlobalActivationHistorySpike
import DGamma.CP5O20RetainedClosingIndexSpike
import DGamma.CP5RawClosingRankSpike
import DGamma.Metatheory
import Control.Relation

import Data.List.Elem
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

||| Follow the ACTUAL accepted side scan. Every retained stamp lies at or
||| after the incoming cut; any actual Unload of its raw parent in this tape
||| lies strictly before it. Ordinary and discarded heads never create rows.
export
0 l3r7RetainedChronologyBoundary :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (offset : Nat) -> (index : RegistrationIndexState name) ->
  {first, finalState : SystemState name key value world error} ->
  (trace : Transitions first finalState) -> (finalIndex : RegistrationIndexState name) ->
  (events : List (RegistrationEvent name key world error value)) ->
  (0 actual : O20NativeActivationScan nameEq offset index trace finalIndex events) ->
  (event : RegistrationEvent name key world error value) -> (0 member : Elem event events) ->
  ( LTE offset (generationBirthOrdinal (eventChildGeneration event)),
    (site : Nat) -> rawClosingActionAt name key world error value site trace = Just (LUnload (eventParent event)) ->
      LT (offset + site) (generationBirthOrdinal (eventChildGeneration event)))
l3r7RetainedChronologyBoundary {name} {key} {world} {error} {value}
  nameEq offset (MkRegistrationIndexState live activations counts deleted) trace finalIndex events actual event member =
    case actual of
      O20ActivationScanEnd => absurd member
      O20ActivationScanOrdinary action edge rest shape ordinary later =>
        advance edge rest (l3r7RetainedChronologyBoundary nameEq (S offset)
          (advanceRegistrationIndex @{nameEq} offset action (MkRegistrationIndexState live activations counts deleted))
          rest finalIndex events later event member)
      O20ActivationScanDeleted {child} {parent} {component} edge rest shape closing later =>
        advance edge rest (l3r7RetainedChronologyBoundary nameEq (S offset)
          (advanceDeletedRegistrationIndex @{nameEq} offset child parent component (MkRegistrationIndexState live activations counts deleted))
          rest finalIndex events later event member)
      O20ActivationScanRetained {child} {parent} {component} {events = remaining} edge rest shape openBirth later =>
        case member of
          Here => (reflexive, impossibleSite child parent component edge rest shape openBirth)
          There inRest => advance edge rest (l3r7RetainedChronologyBoundary nameEq (S offset)
            (advanceSurvivingRegistrationIndex @{nameEq} offset child parent component (MkRegistrationIndexState live activations counts deleted))
            rest finalIndex remaining later event inRest)
  where
    0 advance : {middle : SystemState name key value world error} ->
      (edge : Transition first middle) -> (rest : Transitions middle finalState) ->
      ( LTE (S offset) (generationBirthOrdinal (eventChildGeneration event)),
        (site : Nat) -> rawClosingActionAt name key world error value site rest = Just (LUnload (eventParent event)) ->
          LT (S offset + site) (generationBirthOrdinal (eventChildGeneration event))) ->
      ( LTE offset (generationBirthOrdinal (eventChildGeneration event)),
        (site : Nat) -> rawClosingActionAt name key world error value site (MoreTransitions edge rest) = Just (LUnload (eventParent event)) ->
          LT (offset + site) (generationBirthOrdinal (eventChildGeneration event)))
    advance edge rest (inRest, laterBirth) = (lteSuccLeft inRest, fromHead inRest laterBirth)
      where
        0 fromHead : LTE (S offset) (generationBirthOrdinal (eventChildGeneration event)) ->
          ((site : Nat) -> rawClosingActionAt name key world error value site rest = Just (LUnload (eventParent event)) ->
            LT (S offset + site) (generationBirthOrdinal (eventChildGeneration event))) ->
          (site : Nat) -> rawClosingActionAt name key world error value site (MoreTransitions edge rest) = Just (LUnload (eventParent event)) ->
          LT (offset + site) (generationBirthOrdinal (eventChildGeneration event))
        fromHead inRest laterBirth Z observed =
          replace {p = \n => LT n (generationBirthOrdinal (eventChildGeneration event))} (sym (plusZeroRightNeutral offset)) inRest
        fromHead inRest laterBirth (S site) observed =
          replace {p = \n => LT n (generationBirthOrdinal (eventChildGeneration event))}
            (plusSuccRightSucc offset site) (laterBirth site observed)

    0 impossibleSite : {middle : SystemState name key value world error} ->
      (child, parent : name) -> (component : Component key value world error) ->
      (edge : Transition first middle) -> (rest : Transitions middle finalState) ->
      transitionAction edge = OInsert child (ChildOf parent) component ->
      SurvivingRegistration (registrationEventAt @{nameEq} offset (MkRegistrationIndexState live activations counts deleted)
        child parent component) rest ->
      (site : Nat) -> rawClosingActionAt name key world error value site (MoreTransitions edge rest) = Just (LUnload parent) ->
      LT (offset + site) offset
    impossibleSite child parent component (Fired eqN eqK action tag checked) rest shape openBirth Z observed =
      case trans (sym shape) (justInjective observed) of Refl impossible
    impossibleSite child parent component edge rest shape openBirth (S site) observed =
      void (noClose (survivingParentEpisodeOpen openBirth)
        (o20IndexedUnloadOccurs name key world error value rest site parent observed))
      where
        0 noClose : {start, stop : SystemState name key value world error} ->
          {suffix : Transitions start stop} -> NoParentUnload parent suffix -> ActionOccurs (LUnload parent) suffix -> Void
        noClose NoParentUnloadEnd occurrence impossible
        noClose (NoParentUnloadStep _ _ distinct _) (ActionOccursHere _ _ exact) = distinct exact
        noClose (NoParentUnloadStep _ _ _ further) (ActionOccursLater _ _ occurrence) = noClose further occurrence

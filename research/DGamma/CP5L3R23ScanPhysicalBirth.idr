module DGamma.CP5L3R23ScanPhysicalBirth

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R22IndexPrefix
import DGamma.CP5L3R23PhysicalClassification
import DGamma.CP5L3R23ClosingCut
import DGamma.CP5O20GlobalActivationHistorySpike
import DGamma.CP5RawClosingRankSpike
import DGamma.Metatheory
import Data.List.Elem
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

||| Descend the accepted unilateral scanner to one physical action readback.
||| Read the retained descriptor and membership without constructing a retained
||| cut in this traversal. A discarded head keeps its actual closure and prefix.
public export
0 l3r23ScanPhysicalBirth :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {initial, finalState : SystemState name key value world error} ->
  {nameEq : DecEq name} -> {finalIndex : RegistrationIndexState name} ->
  {whole : Transitions initial finalState} ->
  {events : List (RegistrationEvent name key world error value)} ->
  O20NativeActivationScan nameEq Z emptyRegistrationIndex whole finalIndex events ->
  (child, parent : name) -> (component : Component key value world error) -> (at : Nat) ->
  rawClosingActionAt name key world error value at whole = Just (OInsert child (ChildOf parent) component) ->
  L3R23PhysicalClassification nameEq whole events child parent component at
l3r23ScanPhysicalBirth {name} {key} {world} {error} {value} {nameEq}
  {initial} {finalState} {finalIndex} {whole} scan child parent component at readback =
    seek (L3R22AtOrigin whole) scan at readback Refl
  where
    0 headAction : {first, middle : SystemState name key value world error} ->
      (edge : Transition first middle) -> (rest : Transitions middle finalState) ->
      rawClosingActionAt name key world error value Z (MoreTransitions edge rest) =
        Just (OInsert child (ChildOf parent) component) ->
      transitionAction edge = OInsert child (ChildOf parent) component
    headAction edge rest seen = justInjective (trans (sym
      (rawClosingActionAtSplit name key world error value NoTransitions edge rest)) seen)

    0 addMember : {available : List (RegistrationEvent name key world error value)} ->
      (head : RegistrationEvent name key world error value) ->
      L3R23PhysicalClassification nameEq whole available child parent component at ->
      L3R23PhysicalClassification nameEq whole (head :: available) child parent component at
    addMember head (Left (event ** (found, sameChild, sameParent, sameComponent, stamp))) =
      Left (event ** (There found, sameChild, sameParent, sameComponent, stamp))
    addMember head (Right cut) = Right cut

    0 acceptHead : {headSite : Nat} ->
      (headIndex : RegistrationIndexState name) ->
      {laterEvents : List (RegistrationEvent name key world error value)} ->
      L3R23PhysicalClassification nameEq whole
        (registrationEventAt @{nameEq} headSite headIndex child parent component :: laterEvents)
        child parent component headSite
    acceptHead {headSite} (MkRegistrationIndexState live activations counts deleted) =
      Left (registrationEventAt @{nameEq} headSite (MkRegistrationIndexState live activations counts deleted)
        child parent component ** (Here, Refl, Refl, Refl, Refl))

    0 seek : {hereState : SystemState name key value world error} ->
      {tape : Transitions hereState finalState} -> {site : Nat} ->
      {index : RegistrationIndexState name} ->
      {available : List (RegistrationEvent name key world error value)} ->
      L3R22IndexPrefix nameEq whole tape site index ->
      O20NativeActivationScan nameEq site index tape finalIndex available ->
      (offset : Nat) ->
      rawClosingActionAt name key world error value offset tape = Just (OInsert child (ChildOf parent) component) ->
      site + offset = at ->
      L3R23PhysicalClassification nameEq whole available child parent component at
    seek prior O20ActivationScanEnd offset seen coordinate = case seen of Refl impossible
    seek prior (O20ActivationScanOrdinary action edge rest shape ordinary later) Z seen coordinate =
      case trans (sym ordinary) (cong isGeneratedRegistrationAction
        (trans (sym shape) (headAction edge rest seen))) of Refl impossible
    seek {site} prior (O20ActivationScanOrdinary action edge rest shape ordinary later) (S offset) seen coordinate =
      seek (L3R22PastOrdinary action edge rest shape ordinary prior) later offset seen
        (trans (plusSuccRightSucc site offset) coordinate)
    seek {site} {index} prior (O20ActivationScanDeleted edge rest shape discarded later) Z seen coordinate =
      case trans (sym shape) (headAction edge rest seen) of
        Refl => replace {p = L3R23PhysicalClassification nameEq whole _ child parent component}
          (trans (sym (plusZeroRightNeutral site)) coordinate)
          (Right (MkL3R23ClosingCut index _ _ edge rest prior shape discarded))
    seek {site} prior (O20ActivationScanDeleted edge rest shape discarded later) (S offset) seen coordinate =
      seek (L3R22PastDeleted edge rest shape discarded prior) later offset seen
        (trans (plusSuccRightSucc site offset) coordinate)
    seek {site} {index} prior
      (O20ActivationScanRetained edge rest shape retained later) Z seen coordinate =
        case trans (sym shape) (headAction edge rest seen) of
          Refl => replace {p = L3R23PhysicalClassification nameEq whole _ child parent component}
            (trans (sym (plusZeroRightNeutral site)) coordinate)
            (acceptHead {headSite = site} index)
    seek {site} {index} prior
      (O20ActivationScanRetained {child = nextChild} {parent = nextParent} {component = nextComponent}
        edge rest shape retained later) (S offset) seen coordinate =
          addMember (registrationEventAt @{nameEq} site index nextChild nextParent nextComponent)
            (seek (L3R22PastRetained edge rest shape retained prior) later offset seen
              (trans (plusSuccRightSucc site offset) coordinate))

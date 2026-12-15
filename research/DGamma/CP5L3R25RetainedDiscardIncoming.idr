module DGamma.CP5L3R25RetainedDiscardIncoming

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R25DiscardHasSite
import DGamma.CP5L3R25OrdinaryDiscardFrame
import DGamma.CP5L3R25RetainedDiscardFrame
import DGamma.CP5L3R25RetainedSiteFloor
import DGamma.CP5O20GlobalActivationHistorySpike
import Data.List.Elem
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

||| No step in this segment can mark one of its own retained event stamps
||| discarded. An arbitrary incoming index is not presumed authentic.
public export
0 l3r25RetainedDiscardIncoming :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {first, finalState : SystemState name key value world error} ->
  {tape : Transitions first finalState} ->
  {site : Nat} -> {index, finalIndex : RegistrationIndexState name} ->
  {events : List (RegistrationEvent name key world error value)} ->
  O20NativeActivationScan nameEq site index tape finalIndex events ->
  (event : RegistrationEvent name key world error value) -> Elem event events ->
  Elem (eventChildGeneration event) (indexedDeletedGenerations finalIndex) ->
  Elem (eventChildGeneration event) (indexedDeletedGenerations index)
l3r25RetainedDiscardIncoming O20ActivationScanEnd event retained discarded = absurd retained
l3r25RetainedDiscardIncoming {nameEq} {site} {index}
  (O20ActivationScanOrdinary op _ _ _ _ later) event retained discarded =
    replace {p = Elem (eventChildGeneration event)} (l3r25OrdinaryDiscardFrame nameEq site index op)
      (l3r25RetainedDiscardIncoming later event retained discarded)
l3r25RetainedDiscardIncoming {name} {site} {index = MkRegistrationIndexState _ _ _ deleted}
  (O20ActivationScanDeleted {child} _ _ _ _ later) event retained discarded =
    beforeHead (eventChildGeneration event) (l3r25RetainedSiteFloor later event retained)
      (l3r25RetainedDiscardIncoming later event retained discarded)
  where
    0 beforeHead : (stamp : RegistrationGeneration name) ->
      LTE (S site) (generationBirthOrdinal stamp) ->
      Elem stamp (MkRegistrationGeneration child site :: deleted) -> Elem stamp deleted
    beforeHead _ floor Here = void (succNotLTEpred floor)
    beforeHead _ _ (There incoming) = incoming
l3r25RetainedDiscardIncoming {nameEq} {site} {index = MkRegistrationIndexState live activations counts deleted}
  (O20ActivationScanRetained {child} {parent} {component} _ _ _ _ later) _ Here discarded =
    case l3r25DiscardHasSite later (MkRegistrationGeneration child site) discarded of
      Left incoming => replace {p = Elem (MkRegistrationGeneration child site)}
        (l3r25RetainedDiscardFrame nameEq site (MkRegistrationIndexState live activations counts deleted)
          child parent component) incoming
      Right newer => void (succNotLTEpred newer)
l3r25RetainedDiscardIncoming {nameEq} {site} {index}
  (O20ActivationScanRetained {child} {parent} {component} _ _ _ _ later) event (There retained) discarded =
    replace {p = Elem (eventChildGeneration event)} (l3r25RetainedDiscardFrame nameEq site index child parent component)
      (l3r25RetainedDiscardIncoming later event retained discarded)

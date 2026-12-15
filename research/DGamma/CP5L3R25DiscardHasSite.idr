module DGamma.CP5L3R25DiscardHasSite

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R25OrdinaryDiscardFrame
import DGamma.CP5L3R25RetainedDiscardFrame
import DGamma.CP5O20GlobalActivationHistorySpike
import Data.List.Elem
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

||| A final discard was either incoming to this scan, or written at a
||| physical site at or after this cut. Retained and ordinary edges never
||| manufacture a discard, even if they mention the same raw name.
public export
0 l3r25DiscardHasSite :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {first, finalState : SystemState name key value world error} ->
  {tape : Transitions first finalState} ->
  {site : Nat} -> {index, finalIndex : RegistrationIndexState name} ->
  {events : List (RegistrationEvent name key world error value)} ->
  O20NativeActivationScan nameEq site index tape finalIndex events ->
  (stamp : RegistrationGeneration name) -> Elem stamp (indexedDeletedGenerations finalIndex) ->
  Either (Elem stamp (indexedDeletedGenerations index)) (LTE site (generationBirthOrdinal stamp))
l3r25DiscardHasSite O20ActivationScanEnd stamp member = Left member
l3r25DiscardHasSite {nameEq} {site} {index} (O20ActivationScanOrdinary op _ _ _ _ later) stamp member =
  case l3r25DiscardHasSite later stamp member of
    Left incoming => Left (replace {p = Elem stamp} (l3r25OrdinaryDiscardFrame nameEq site index op) incoming)
    Right newer => Right (lteSuccLeft newer)
l3r25DiscardHasSite {site} {index = MkRegistrationIndexState _ _ _ _}
  (O20ActivationScanDeleted _ _ _ _ later) stamp member =
    case l3r25DiscardHasSite later stamp member of
      Left Here => Right reflexive
      Left (There incoming) => Left incoming
      Right newer => Right (lteSuccLeft newer)
l3r25DiscardHasSite {nameEq} {site} {index}
  (O20ActivationScanRetained {child} {parent} {component} _ _ _ _ later) stamp member =
    case l3r25DiscardHasSite later stamp member of
      Left incoming => Left (replace {p = Elem stamp} (l3r25RetainedDiscardFrame nameEq site index child parent component) incoming)
      Right newer => Right (lteSuccLeft newer)

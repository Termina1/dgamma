module DGamma.CP5L3R27RejectClosingAtResident

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R18ClosingRow
import DGamma.CP5L3R24ResidentPeer
import DGamma.CP5L3R25RejectClosingScope
import DGamma.CP5L3R25RetainedNotDiscarded
import DGamma.CP5O20GlobalActivationHistorySpike
import Data.List.Elem
import Decidable.Equality

%default total
%unbound_implicits off

||| Once the chosen inverse identifies the queried key with a resident
||| retained event, its actual retained stamp precludes an R18 closing row.
public export
0 l3r27RejectClosingAtResident :
  {name, key, world, error : Type} -> {value : key -> Type} -> {nameEq : DecEq name} ->
  {first, finalState : SystemState name key value world error} ->
  {whole : Transitions first finalState} -> {finalIndex : RegistrationIndexState name} ->
  {events : List (RegistrationEvent name key world error value)} -> {actor : name} ->
  O20NativeActivationScan nameEq Z emptyRegistrationIndex whole finalIndex events ->
  (event : RegistrationEvent name key world error value) -> Elem event events ->
  L3R24ResidentPeer nameEq finalState finalIndex event -> actor = eventChild event ->
  Not (L3R18ClosingRow nameEq (indexedLiveGenerations finalIndex) (indexedDeletedGenerations finalIndex) finalState actor)
l3r27RejectClosingAtResident {nameEq} {finalIndex} scanned event member living same row =
  l3r25RejectClosingScope
    (trans (cong (\keyAt => lookupCurrentGeneration @{nameEq} keyAt (indexedLiveGenerations finalIndex)) same) (fst living))
    (l3r25RetainedNotDiscarded scanned event member) row

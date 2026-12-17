module DGamma.CP5L3R26DischargeClosingDemand

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R23ClosingCut
import DGamma.CP5L3R23LiveResolution
import DGamma.CP5L3R26ClosingDemand
import DGamma.CP5L3R26ClosingRowFromCut
import DGamma.CP5O20GlobalActivationHistorySpike
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| Supply the exact closing row, if this resolution returned a real
||| closing cut. The peer payload is not inspected in the retained case.
public export
0 l3r26DischargeClosingDemand :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {initial, finalState : SystemState name key value world error} ->
  {whole : Transitions initial finalState} -> {finalIndex : RegistrationIndexState name} ->
  {events : List (RegistrationEvent name key world error value)} ->
  {peerResult : RegistrationEvent name key world error value -> Type} ->
  O20NativeActivationScan nameEq Z emptyRegistrationIndex whole finalIndex events ->
  AlignedTransitions name key world error value nameEq keyEq whole ->
  {child : name} -> {stamp : RegistrationGeneration name} ->
  lookupCurrentGeneration @{nameEq} child (indexedLiveGenerations finalIndex) = Just stamp ->
  (query : L3R23LiveResolution nameEq whole events peerResult child stamp) ->
  L3R26ClosingDemand finalIndex query
l3r26DischargeClosingDemand _ _ _ (L3R23LiveRoot _ _) = ()
l3r26DischargeClosingDemand scanned aligned found (L3R23LiveClosing origin _ closing) =
  l3r26ClosingRowFromCut scanned aligned origin closing found
l3r26DischargeClosingDemand _ _ _ (L3R23LiveRetained _ _ _ _ _ _ _ _ _) = ()

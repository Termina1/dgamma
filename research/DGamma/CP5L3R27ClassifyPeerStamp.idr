module DGamma.CP5L3R27ClassifyPeerStamp

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5CurrentGenerationBirthSpike
import DGamma.CP5L3R18ClosingRow
import DGamma.CP5L3R23ClassifyLiveOrigin
import DGamma.CP5L3R23DispositionForOrigin
import DGamma.CP5L3R27PeerStamp
import DGamma.CP5O20GlobalActivationHistorySpike
import Decidable.Equality

%default total
%unbound_implicits off

||| The scope exception gives its own closing row. Otherwise classify
||| the exact mapped current stamp in the peer's original native scan.
public export
0 l3r27ClassifyPeerStamp :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {initial, finalState : SystemState name key value world error} ->
  {whole : Transitions initial finalState} -> {finalIndex : RegistrationIndexState name} ->
  {events : List (RegistrationEvent name key world error value)} ->
  {chosenPeer, fixedPeer : name} -> {mapped : RegistrationGeneration name} ->
  O20NativeActivationScan nameEq Z emptyRegistrationIndex whole finalIndex events ->
  L3R27PeerStamp nameEq (indexedLiveGenerations finalIndex) (indexedDeletedGenerations finalIndex)
    finalState chosenPeer fixedPeer mapped ->
  Either (L3R18ClosingRow nameEq (indexedLiveGenerations finalIndex) (indexedDeletedGenerations finalIndex) finalState chosenPeer)
    (stamp : RegistrationGeneration name **
      (chosenPeer = fixedPeer, mapped = stamp,
       lookupCurrentGeneration @{nameEq} chosenPeer (indexedLiveGenerations finalIndex) = Just stamp,
       (birth : CurrentGenerationBirth name key world error value whole chosenPeer stamp **
         L3R23DispositionForOrigin nameEq whole events chosenPeer (generationBirthOrdinal stamp)
           (currentBirthComponent birth) (currentBirthParent birth))))
l3r27ClassifyPeerStamp _ (L3R27ScopeClosing row) = Left row
l3r27ClassifyPeerStamp {chosenPeer} scan (L3R27ScopeMapped unchanged stamp mapped current) =
  Right (stamp ** (unchanged, mapped, current, l3r23ClassifyLiveOrigin scan chosenPeer stamp current))

module DGamma.CP5L3R26ClosingDemand

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R18ClosingRow
import DGamma.CP5L3R23LiveResolution
import Decidable.Equality

%default total
%unbound_implicits off

||| Only the closing-born result demands an R18 row. In particular a
||| retained query need not resolve the CP3-only peer removal disjunction.
public export
0 L3R26ClosingDemand :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {initial, finalState : SystemState name key value world error} ->
  {whole : Transitions initial finalState} ->
  {events : List (RegistrationEvent name key world error value)} ->
  {peerResult : RegistrationEvent name key world error value -> Type} ->
  (finalIndex : RegistrationIndexState name) ->
  {child : name} -> {stamp : RegistrationGeneration name} ->
  L3R23LiveResolution nameEq whole events peerResult child stamp -> Type
L3R26ClosingDemand finalIndex (L3R23LiveRoot _ _) = ()
L3R26ClosingDemand {nameEq} {finalState} finalIndex {child} {stamp} (L3R23LiveClosing _ _ _) =
  (row : L3R18ClosingRow nameEq (indexedLiveGenerations finalIndex) (indexedDeletedGenerations finalIndex) finalState child **
    ordinal row = generationBirthOrdinal stamp)
L3R26ClosingDemand finalIndex (L3R23LiveRetained _ _ _ _ _ _ _ _ _) = ()

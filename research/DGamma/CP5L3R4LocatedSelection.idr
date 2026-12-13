module DGamma.CP5L3R4LocatedSelection

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5ConfluenceDeletionChainSpike
import DGamma.Metatheory
import Data.List.Elem
import Decidable.Equality

%default total
%unbound_implicits off

||| Membership at its actual deletion step. A later selection records the
||| next tape's stamp and the precise pullback through this step's certified
||| generation map. It does not assert membership in the original selection.
public export
0 L3R4LocatedSelection :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {initial, sourceFinal, targetFinal : SystemState name key value world error} ->
  {source : Transitions initial sourceFinal} -> {target : Transitions initial targetFinal} ->
  ClosingFreeDeletionDerivation name key world error value protocol nameEq keyEq source target ->
  RegistrationGeneration name -> Type
L3R4LocatedSelection (ClosingFreeDeletionDone trace) stamp = Void
L3R4LocatedSelection (ClosingFreeDeletionStep trace premises candidate step target rest) stamp =
  Either (Elem stamp (selectedRegistrations candidate))
    (later : RegistrationGeneration name **
      (generationBackward (deletionProducerGenerationRenaming (deletionProducerCapital step)) later = stamp,
       L3R4LocatedSelection rest later))

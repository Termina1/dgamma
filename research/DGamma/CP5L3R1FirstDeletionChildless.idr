module DGamma.CP5L3R1FirstDeletionChildless

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.Metatheory
import DGamma.CP4DeletionChildlessInvariant
import DGamma.CP4DeletionGenerationScan
import DGamma.CP4DeletionPlanBoundary
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5ConfluenceDeletionChainSpike
import Data.List.Elem
import Decidable.Equality

%default total
%unbound_implicits off

||| Read only the generations selected by the first real deletion step,
||| which is still indexed by the original tape. Later selections occur on
||| shorter traces and must not be read as being original selections.
public export
l3r1FirstDeletionGenerations :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {initial, finalState, reducedFinal : SystemState name key value world error} ->
  {original : Transitions initial finalState} -> {reduced : Transitions initial reducedFinal} ->
  ClosingFreeDeletionDerivation name key world error value protocol nameEq keyEq original reduced ->
  List (RegistrationGeneration name)
l3r1FirstDeletionGenerations (ClosingFreeDeletionDone _) = []
l3r1FirstDeletionGenerations (ClosingFreeDeletionStep _ _ candidate _ _ _) = selectedRegistrations candidate

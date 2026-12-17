module DGamma.CP5L3R22StampOwnerAtCut

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP4DeletionGenerationStamped
import DGamma.CP4DeletionBoundaryPlan
import DGamma.CP5L3R22IndexPrefix
import DGamma.CP5L3R22ReadLivePrefix
import Decidable.Equality

%default total
%unbound_implicits off

||| Read the raw owner carried by the exact generation, at any real native
||| cut. This does not identify that generation with a later same-name row.
public export
0 l3r22StampOwnerAtCut :
  {name, key, world, error : Type} -> {value : key -> Type} -> {nameEq : DecEq name} ->
  {initial, current, finalState : SystemState name key value world error} ->
  {whole : Transitions initial finalState} -> {rest : Transitions current finalState} ->
  {site : Nat} -> {index : RegistrationIndexState name} ->
  L3R22IndexPrefix nameEq whole rest site index ->
  (query : name) -> (stamp : RegistrationGeneration name) ->
  lookupCurrentGeneration @{nameEq} query (indexedLiveGenerations index) = Just stamp ->
  generationName stamp = query
l3r22StampOwnerAtCut {nameEq} {index} scanned query stamp found = case l3r22ReadLivePrefix scanned of
  (_ ** (_, _, liveScan)) => generationTraceScanPreservesStamped nameEq liveScan emptyGenerationEnvironmentStamped
    query stamp (currentGenerationEntryFromLookup nameEq query stamp (indexedLiveGenerations index) found)

module DGamma.CP5L3R24EmptyScanStampOwner

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP4DeletionBoundaryPlan
import DGamma.CP4DeletionGenerationStamped
import Decidable.Equality

%default total
%unbound_implicits off

||| The name component of an authenticated live stamp is its actual lookup
||| key. In particular two reads of one stamp cannot name different actors.
public export
0 l3r24EmptyScanStampOwner :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {initial, finalState : SystemState name key value world error} ->
  {whole : Transitions initial finalState} ->
  {last : Nat} -> {finalLive : GenerationEnvironment name} ->
  GenerationTraceScan nameEq Z [] whole last finalLive ->
  (child : name) -> (stamp : RegistrationGeneration name) ->
  lookupCurrentGeneration @{nameEq} child finalLive = Just stamp -> generationName stamp = child
l3r24EmptyScanStampOwner {nameEq} {finalLive} scanned child stamp found =
  generationTraceScanPreservesStamped nameEq scanned emptyGenerationEnvironmentStamped
    child stamp (currentGenerationEntryFromLookup nameEq child stamp finalLive found)

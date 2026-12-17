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

||| Childlessness at the ORIGINAL final state, for a current generation that
||| is actually among the FIRST deletion's selected generations. The native
||| no-episode proof and all health/discipline inputs come from that step;
||| neither its no-episode proof nor a later reduced endpoint is a premise.
export
0 l3r1FirstSelectionChildless :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (protocol : RegistrationProtocol key value world error) ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  {initial, finalState, reducedFinal : SystemState name key value world error} ->
  {original : Transitions initial finalState} -> {reduced : Transitions initial reducedFinal} ->
  (derivation : ClosingFreeDeletionDerivation name key world error value protocol nameEq keyEq original reduced) ->
  (selected : name) -> (generation : RegistrationGeneration name) ->
  Elem (selected, generation) (scanFinalLive (scanGenerations nameEq 0 [] original)) ->
  Elem generation (l3r1FirstDeletionGenerations derivation) ->
  hasChild {name = name} {key = key} {value = value} {world = world} {error = error}
    @{nameEq} selected (registry finalState) = False
l3r1FirstSelectionChildless protocol nameEq keyEq (ClosingFreeDeletionDone trace)
  selected generation present member = absurd member
l3r1FirstSelectionChildless protocol nameEq keyEq (ClosingFreeDeletionStep trace premises candidate step target rest)
  selected generation present member =
    reachedCurrentRegisteredChildless protocol nameEq keyEq (selectedRegistrations candidate) trace
      (scanFinalOrdinal (scanGenerations nameEq 0 [] trace)) (scanFinalLive (scanGenerations nameEq 0 [] trace))
      (generationScan (scanGenerations nameEq 0 [] trace))
      (replayAligned (chainReplayCapital premises)) (replayDiscipline (chainReplayCapital premises))
      (replayInitialWellFormed (chainReplayCapital premises)) (selectedChildrenHaveNoEpisode candidate)
      selected generation present member

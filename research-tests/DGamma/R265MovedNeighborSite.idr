module DGamma.R265MovedNeighborSite

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5O19CartesianCursorSpike
import DGamma.R239PhysicalTail
import DGamma.R240ActualOutcome
import DGamma.R240SealedHead
import DGamma.R258RootCursor
import DGamma.R265SealedStep
import Decidable.Equality

%default total
%unbound_implicits off

||| Identify the moved child on the seal's actual returned tape. The
||| new ordinal is the prior pending-root ordinal, with both labels.
public export
0 r265MovedNeighborSite : {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} -> {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {initial, final : SystemState name key value world error} -> {source : Transitions initial final} ->
  {root : name} -> {component : Component key value world error} -> {origin, position : Nat} ->
  (packet : R258RootCursor name key world error value protocol nameEq keyEq source root component origin position) ->
  {request : Action name key value world error} ->
  {view : R240SuffixHead (afterActionOccurrence (actualOccurrence (rootSite packet))) request} ->
  (node : R265SealedStep packet view) ->
  R239MeasuredSite (transitionAction (suffixHead view)) (transitionTag (suffixHead view)) position (swappedTrace (sealedReplay node))
r265MovedNeighborSite packet node =
  r240MeasureLabelled (swappedTrace (sealedReplay node)) (beforeActionOccurrence (actualOccurrence (rootSite packet)))
    (movedRight (sealedDiamond node))
    (MoreTransitions (movedLeft (sealedDiamond node)) (replayedSuffix (sealedReplay node)))
    (sym (swappedDecomposition (sealedReplay node)))
    (movedRightAction (sealedDiamond node)) (movedRightTag (sealedDiamond node)) (actualOrdinal (rootSite packet))

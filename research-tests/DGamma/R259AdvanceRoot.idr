module DGamma.R259AdvanceRoot

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5ConfluenceCanonicalSortSpike
import DGamma.CP5ConfluenceDeletionChainSpike
import DGamma.CP5O19CartesianCursorSpike
import DGamma.CP5O19ReplayObservationSpike
import DGamma.R239PhysicalTail
import DGamma.R258RootCursor
import DGamma.R258MovedRootSite
import DGamma.R258MovedRootOrigin
import DGamma.R259RootCrossing
import DGamma.R259LocalRootChain
import DGamma.R259FollowFiniteOrigin
import Decidable.Equality

%default total
%unbound_implicits off

public export
0 r259AdvanceRoot : {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} -> {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {initial, final, last : SystemState name key value world error} -> {source : Transitions initial final} ->
  {root : name} -> {component : Component key value world error} -> {origin, position : Nat} ->
  (packet : R258RootCursor name key world error value protocol nameEq keyEq source root component origin position) ->
  (right : Transition (actionAfterState (actualOccurrence (rootSite packet))) last) ->
  (rest : Transitions last (cursorFinal (rootCursor packet))) ->
  (crossing : R259RootCrossing name key world error value protocol nameEq keyEq (cursorTrace (rootCursor packet))
    (beforeActionOccurrence (actualOccurrence (rootSite packet))) (locatedTransition (actualOccurrence (rootSite packet))) right rest root) ->
  (next : R258RootCursor name key world error value protocol nameEq keyEq source root component origin (S position) **
    the (end : SystemState name key value world error ** Transitions initial end)
      (cursorFinal (rootCursor next) ** cursorTrace (rootCursor next)) =
      (replayedFinal (adjacentResult crossing) ** swappedTrace (adjacentResult crossing)))
r259AdvanceRoot {name} {key} {world} {error} {value} {protocol} {nameEq} {keyEq}
    {root} {component} {position} packet right rest crossing =
  (MkR258RootCursor
    (MkO19ReachedCursor (replayedFinal (adjacentResult crossing)) (swappedTrace (adjacentResult crossing))
      (swappedPremises (adjacentResult crossing))
      (uniqueInsertionsAfterFiniteDerivation name key world error value protocol nameEq keyEq localChain (cursorUnique (rootCursor packet)))
      (o19AppendFinite (cursorDerivation (rootCursor packet)) localChain))
    (MkR239MeasuredSite (actualOccurrence movedSite)
      (trans (actualOrdinal movedSite) (cong S (actualOrdinal (rootSite packet)))) (actualRule movedSite))
    (r259FollowFiniteOrigin (cursorDerivation (rootCursor packet)) localChain
      (actualOccurrence (rootSite packet)) (actualOccurrence movedSite) (rootOriginOrdinal packet)
      (r258MovedRootOrigin (adjacentResult crossing) movedSite))
    (sameExternalOrchestrationTransitiveSpike nameEq (rootLiteralExternal packet)
      (swappedSameExternalInputs (adjacentResult crossing))) ** Refl)
  where
    0 movedSite : R239MeasuredSite (OInsert root Root component) OInsertTag
      (S (locatedActionOrdinal (actualOccurrence (rootSite packet)))) (swappedTrace (adjacentResult crossing))
    movedSite = r258MovedRootSite (beforeActionOccurrence (actualOccurrence (rootSite packet)))
      (adjacentDiamond crossing) (adjacentResult crossing) (locatedAction (actualOccurrence (rootSite packet))) (actualRule (rootSite packet))

    0 localChain : FiniteAdjacentSwapDerivation name key world error value protocol nameEq keyEq
      (cursorTrace (rootCursor packet)) (swappedTrace (adjacentResult crossing))
    localChain = r259LocalRootChain (cursorTrace (rootCursor packet)) (beforeActionOccurrence (actualOccurrence (rootSite packet)))
      (locatedTransition (actualOccurrence (rootSite packet))) right rest (locatedAction (actualOccurrence (rootSite packet))) crossing

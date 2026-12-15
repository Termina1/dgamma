module DGamma.R265NextPending

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5ConfluenceCanonicalSortSpike
import DGamma.CP5ConfluenceDeletionChainSpike
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5O19CartesianCursorSpike
import DGamma.CP5O19ReplayObservationSpike
import DGamma.CP5UniqueRawNameInsertions
import DGamma.R239PhysicalTail
import DGamma.R240SealedHead
import DGamma.R258MovedRootOrigin
import DGamma.R258MovedRootSite
import DGamma.R258RootCursor
import DGamma.R259FollowFiniteOrigin
import DGamma.R265SealedStep
import Decidable.Equality

%default total
%unbound_implicits off

||| Advance the same pending root by exactly one physical cell. The new
||| cursor is on the seal's actual returned tape with a nonempty native
||| extension and the same original root and literal external inputs.
public export
0 r265NextPending : {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} -> {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {initial, final : SystemState name key value world error} -> {source : Transitions initial final} ->
  {root : name} -> {component : Component key value world error} -> {origin, position : Nat} ->
  (packet : R258RootCursor name key world error value protocol nameEq keyEq source root component origin position) ->
  {request : Action name key value world error} ->
  {view : R240SuffixHead (afterActionOccurrence (actualOccurrence (rootSite packet))) request} ->
  (node : R265SealedStep packet view) ->
  (next : R258RootCursor name key world error value protocol nameEq keyEq source root component origin (S position) **
    (the (end : SystemState name key value world error ** Transitions initial end)
      (cursorFinal (rootCursor next) ** cursorTrace (rootCursor next)) =
        (replayedFinal (sealedReplay node) ** swappedTrace (sealedReplay node)),
     NonEmptyFiniteAdjacentSwapDerivation name key world error value protocol nameEq keyEq
       (cursorTrace (rootCursor packet)) (cursorTrace (rootCursor next))))
r265NextPending {name} {key} {world} {error} {value} {protocol} {nameEq} {keyEq} {root} {component}
    {position} packet {view} node =
  (MkR258RootCursor
    (MkO19ReachedCursor (replayedFinal (sealedReplay node)) (swappedTrace (sealedReplay node))
      (swappedPremises (sealedReplay node))
      (uniqueInsertionsAfterFiniteDerivation name key world error value protocol nameEq keyEq chain (cursorUnique (rootCursor packet)))
      (o19AppendFinite (cursorDerivation (rootCursor packet)) chain))
    (MkR239MeasuredSite (actualOccurrence movedSite)
      (trans (actualOrdinal movedSite) (cong S (actualOrdinal (rootSite packet)))) (actualRule movedSite))
    (r259FollowFiniteOrigin (cursorDerivation (rootCursor packet)) chain
      (actualOccurrence (rootSite packet)) (actualOccurrence movedSite) (rootOriginOrdinal packet)
      (r258MovedRootOrigin (sealedReplay node) movedSite))
    (sameExternalOrchestrationTransitiveSpike nameEq (rootLiteralExternal packet)
      (swappedSameExternalInputs (sealedReplay node))) ** (Refl, one))
  where
    0 movedSite : R239MeasuredSite (OInsert root Root component) OInsertTag
      (S (locatedActionOrdinal (actualOccurrence (rootSite packet)))) (swappedTrace (sealedReplay node))
    movedSite = r258MovedRootSite (beforeActionOccurrence (actualOccurrence (rootSite packet)))
      (sealedDiamond node) (sealedReplay node) (locatedAction (actualOccurrence (rootSite packet))) (actualRule (rootSite packet))

    0 orientation : AdjacentSwapOrientationEvidence (locatedTransition (actualOccurrence (rootSite packet))) (suffixHead view)
    orientation = AdjacentOrchestrationOrchestration (locatedTransition (actualOccurrence (rootSite packet))) (suffixHead view)
      (PaperInsertStep (locatedAction (actualOccurrence (rootSite packet)))) (sealedRight node)

    0 one : NonEmptyFiniteAdjacentSwapDerivation name key world error value protocol nameEq keyEq
      (cursorTrace (rootCursor packet)) (swappedTrace (sealedReplay node))
    one = NonEmptyAdjacentSwap (cursorTrace (rootCursor packet)) (beforeActionOccurrence (actualOccurrence (rootSite packet)))
      (locatedTransition (actualOccurrence (rootSite packet))) (suffixHead view) (suffixRest view) orientation
      (sealedDiamond node) (sealedReplay node) (swappedTrace (sealedReplay node)) FiniteAdjacentSwapDone

    0 chain : FiniteAdjacentSwapDerivation name key world error value protocol nameEq keyEq
      (cursorTrace (rootCursor packet)) (swappedTrace (sealedReplay node))
    chain = nonEmptyToFiniteAdjacentSwapDerivation one

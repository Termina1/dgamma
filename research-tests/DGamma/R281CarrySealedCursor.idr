module DGamma.R281CarrySealedCursor

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5ConfluenceCanonicalSortSpike
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5O19CartesianCursorSpike
import DGamma.CP5O19ReplayObservationSpike
import DGamma.CP5UniqueRawNameInsertions
import Decidable.Equality

%default total
%unbound_implicits off

||| Carry an already sealed node. Its own registration safety supplies the
||| orientation of the finite step; this never licenses or executes a swap.
||| The next cursor is on the node's very tape, with its own bundle and
||| transported uniqueness, and its history extends the incoming history.
public export
0 r281CarrySealedCursor :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {initial, final, first, middle, last : SystemState name key value world error} ->
  {source : Transitions initial final} ->
  (prior : O19ReachedCursor name key world error value protocol nameEq keyEq source) ->
  (front : Transitions initial first) -> (left : Transition first middle) ->
  (right : Transition middle last) -> (tail : Transitions last (cursorFinal prior)) ->
  (diamond : LocalRelationalDiamond name key world error value nameEq keyEq left right) ->
  (node : AdjacentSwapResult name key world error value protocol nameEq keyEq
    (cursorTrace prior) front left right tail diamond) ->
  (next : O19ReachedCursor name key world error value protocol nameEq keyEq source **
    (the (finish : SystemState name key value world error ** Transitions initial finish)
      (cursorFinal next ** cursorTrace next) = (replayedFinal node ** swappedTrace node),
     NonEmptyFiniteAdjacentSwapDerivation name key world error value protocol nameEq keyEq
       (cursorTrace prior) (cursorTrace next)))
r281CarrySealedCursor {name} {key} {world} {error} {value} {protocol} {nameEq} {keyEq}
    prior front left right tail diamond node =
  (MkO19ReachedCursor (replayedFinal node) (swappedTrace node) (swappedPremises node)
    (uniqueInsertionsAfterFiniteDerivation name key world error value protocol nameEq keyEq
      step (cursorUnique prior)) (o19AppendFinite (cursorDerivation prior) step) ** (Refl, one))
  where
    0 orientation : CandidateRegistrationSwapSafety left right -> AdjacentSwapOrientationEvidence left right
    orientation (CandidateActivationActivation a b) = AdjacentActivationActivation left right a b
    orientation (CandidateActivationOrchestration a b _) = AdjacentActivationOrchestration left right a b
    orientation (CandidateOrchestrationActivation a b _ _) = AdjacentOrchestrationActivation left right a b
    orientation (CandidateOrchestrationOrchestration a b _ _) = AdjacentOrchestrationOrchestration left right a b

    0 one : NonEmptyFiniteAdjacentSwapDerivation name key world error value protocol nameEq keyEq
      (cursorTrace prior) (swappedTrace node)
    one = NonEmptyAdjacentSwap (cursorTrace prior) front left right tail
      (orientation (registrationSwapSafety diamond)) diamond node (swappedTrace node) FiniteAdjacentSwapDone

    0 step : FiniteAdjacentSwapDerivation name key world error value protocol nameEq keyEq
      (cursorTrace prior) (swappedTrace node)
    step = nonEmptyToFiniteAdjacentSwapDerivation one

module DGamma.R258SecondRootCursor

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5UniqueRawNameInsertions
import DGamma.CP5O19CartesianCursorSpike
import DGamma.R239PhysicalTail
import DGamma.R243ConsecutiveFinalOrigins
import DGamma.R258RootCursor
import DGamma.R258RootCursorFromChain
import Decidable.Equality

%default total
%unbound_implicits off

||| Compose the two adjacent O/A nodes at their common actual intermediate
||| tape. The second site's origin is checked through both native seals.
public export
0 r258SecondRootCursor :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} -> {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {initial, first, middle, last, final : SystemState name key value world error} ->
  (source : Transitions initial final) -> (front : Transitions initial first) ->
  (left : Transition first middle) -> (right : Transition middle last) -> (suffix : Transitions last final) ->
  (d1 : LocalRelationalDiamond name key world error value nameEq keyEq left right) ->
  (n1 : AdjacentSwapResult name key world error value protocol nameEq keyEq source front left right suffix d1) ->
  {next : SystemState name key value world error} ->
  (headEdge : Transition (swappedFinal d1) next) -> (rest : Transitions next (replayedFinal n1)) ->
  (d2 : LocalRelationalDiamond name key world error value nameEq keyEq (movedLeft d1) headEdge) ->
  (n2 : AdjacentSwapResult name key world error value protocol nameEq keyEq (swappedTrace n1)
    (appendTransitions front (MoreTransitions (movedRight d1) NoTransitions)) (movedLeft d1) headEdge rest d2) ->
  {root : name} -> {component : Component key value world error} ->
  transitionAction left = OInsert root Root component -> PaperActivationStep right -> PaperActivationStep headEdge ->
  UniqueRawNameInsertions name key world error value nameEq keyEq source ->
  R239MeasuredSite (OInsert root Root component) OInsertTag (S (S (transitionCount front))) (swappedTrace n2) ->
  (packet : R258RootCursor name key world error value protocol nameEq keyEq source root component
    (transitionCount front) (S (S (transitionCount front))) **
    the (end : SystemState name key value world error ** Transitions initial end)
      (cursorFinal (rootCursor packet) ** cursorTrace (rootCursor packet)) = (replayedFinal n2 ** swappedTrace n2))
r258SecondRootCursor source front left right suffix d1 n1 headEdge rest d2 n2 label beginActivation finishActivation unique hit =
  r258RootCursorFromChain (swappedTrace n2) (swappedPremises n2)
    (FiniteAdjacentSwapStep source front left right suffix
      (AdjacentOrchestrationActivation left right (PaperInsertStep label) beginActivation) d1 n1 (swappedTrace n2)
      (FiniteAdjacentSwapStep (swappedTrace n1) (appendTransitions front (MoreTransitions (movedRight d1) NoTransitions))
        (movedLeft d1) headEdge rest
        (AdjacentOrchestrationActivation (movedLeft d1) headEdge (PaperInsertStep (trans (movedLeftAction d1) label)) finishActivation)
        d2 n2 (swappedTrace n2) FiniteAdjacentSwapDone))
    unique hit (r243ConsecutiveFinalOrigin front d1 n1 n2 (actualOccurrence hit)
      (S (S (transitionCount front))) (S (transitionCount front)) (transitionCount front)
      (actualOrdinal hit) AdjacentMovedLeftOrdinal AdjacentMovedLeftOrdinal)

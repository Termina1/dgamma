module DGamma.R258FirstRootCursor

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5UniqueRawNameInsertions
import DGamma.CP5O19CartesianCursorSpike
import DGamma.R239PhysicalTail
import DGamma.R258RootCursor
import DGamma.R258MovedRootSite
import DGamma.R258MovedRootOrigin
import DGamma.R258RootCursorFromChain
import Decidable.Equality

%default total
%unbound_implicits off

||| Seed the cursor at the first produced O/A node. Its actual moved root
||| and the node's sealed origin jointly determine this intermediate result.
public export
0 r258FirstRootCursor :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} -> {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {initial, first, middle, last, final : SystemState name key value world error} ->
  (source : Transitions initial final) -> (front : Transitions initial first) ->
  (left : Transition first middle) -> (right : Transition middle last) -> (suffix : Transitions last final) ->
  (diamond : LocalRelationalDiamond name key world error value nameEq keyEq left right) ->
  (node : AdjacentSwapResult name key world error value protocol nameEq keyEq source front left right suffix diamond) ->
  {root : name} -> {component : Component key value world error} ->
  transitionAction left = OInsert root Root component -> transitionTag left = OInsertTag -> PaperActivationStep right ->
  UniqueRawNameInsertions name key world error value nameEq keyEq source ->
  (packet : R258RootCursor name key world error value protocol nameEq keyEq source root component
    (transitionCount front) (S (transitionCount front)) **
    the (end : SystemState name key value world error ** Transitions initial end)
      (cursorFinal (rootCursor packet) ** cursorTrace (rootCursor packet)) = (replayedFinal node ** swappedTrace node))
r258FirstRootCursor {name} {key} {world} {error} {value} {protocol} {nameEq} {keyEq} {initial}
    source front left right suffix diamond node {root} {component} labelled tagged active unique =
  observe (r258MovedRootSite front diamond node labelled tagged)
  where
    0 observe :
      (site : R239MeasuredSite (OInsert root Root component) OInsertTag (S (transitionCount front)) (swappedTrace node)) ->
      (packet : R258RootCursor name key world error value protocol nameEq keyEq source root component
        (transitionCount front) (S (transitionCount front)) **
        the (end : SystemState name key value world error ** Transitions initial end)
          (cursorFinal (rootCursor packet) ** cursorTrace (rootCursor packet)) = (replayedFinal node ** swappedTrace node))
    observe site = r258RootCursorFromChain (swappedTrace node) (swappedPremises node)
      (FiniteAdjacentSwapStep source front left right suffix
        (AdjacentOrchestrationActivation left right (PaperInsertStep labelled) active)
        diamond node (swappedTrace node) FiniteAdjacentSwapDone)
      unique site (r258MovedRootOrigin node site)

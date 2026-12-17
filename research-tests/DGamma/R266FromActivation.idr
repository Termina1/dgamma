module DGamma.R266FromActivation

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5O19CartesianCursorSpike
import DGamma.R239PhysicalTail
import DGamma.R240SealedHead
import DGamma.R258RootCursor
import DGamma.R259AdvanceRoot
import DGamma.R259RootCrossing
import DGamma.R266NativeAdvance
import Decidable.Equality

%default total
%unbound_implicits off

||| Use the licensed O/A native node and its R259 returned cursor. The
||| extension is the actual single transposition with a Done suffix.
public export
0 r266FromActivation : {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} -> {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {initial, final : SystemState name key value world error} -> {source : Transitions initial final} ->
  {root : name} -> {component : Component key value world error} -> {origin, position : Nat} ->
  (old : R258RootCursor name key world error value protocol nameEq keyEq source root component origin position) ->
  {request : Action name key value world error} ->
  (head : R240SuffixHead (afterActionOccurrence (actualOccurrence (rootSite old))) request) ->
  (node : R259RootCrossing name key world error value protocol nameEq keyEq (cursorTrace (rootCursor old))
    (beforeActionOccurrence (actualOccurrence (rootSite old))) (locatedTransition (actualOccurrence (rootSite old)))
    (suffixHead head) (suffixRest head) root) -> R266NativeAdvance old head
r266FromActivation {name} {key} {world} {error} {value} {protocol} {nameEq} {keyEq} old head node =
  case r259AdvanceRoot old (suffixHead head) (suffixRest head) node of
    (next ** native) => MkR266NativeAdvance (adjacentDiamond node) (adjacentResult node) next native
      (replace {p = \cap => NonEmptyFiniteAdjacentSwapDerivation name key world error value protocol nameEq keyEq
        (cursorTrace (rootCursor old)) (DPair.snd cap)} (sym native) one)
  where
    0 one : NonEmptyFiniteAdjacentSwapDerivation name key world error value protocol nameEq keyEq
      (cursorTrace (rootCursor old)) (swappedTrace (adjacentResult node))
    one = NonEmptyAdjacentSwap (cursorTrace (rootCursor old)) (beforeActionOccurrence (actualOccurrence (rootSite old)))
      (locatedTransition (actualOccurrence (rootSite old))) (suffixHead head) (suffixRest head)
      (AdjacentOrchestrationActivation (locatedTransition (actualOccurrence (rootSite old))) (suffixHead head)
        (PaperInsertStep (locatedAction (actualOccurrence (rootSite old)))) (adjacentActivation node))
      (adjacentDiamond node) (adjacentResult node) (swappedTrace (adjacentResult node)) FiniteAdjacentSwapDone

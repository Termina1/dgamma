module DGamma.R258LaterRootPlacementBlocked

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.Metatheory
import DGamma.CP5O19SurfaceSpike
import DGamma.R258CutBeforeLastCell
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

||| Refuse canonical placement on this actual tape if its root immediately
||| follows an internal edge with declaration-free source and target. The
||| contradiction uses the purported placement's own availability trail.
public export
0 r258LaterRootPlacementBlocked :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (root : name) -> (component : Component key value world error) ->
  {initial, first, middle, last, final, referenceEnd : SystemState name key value world error} ->
  {reference : Transitions initial referenceEnd} -> {support : SystemState name key value world error} -> {order : List name} ->
  (tape : Transitions initial final) -> (front : Transitions initial first) ->
  (internal : Transition first middle) -> (birthEdge : Transition middle last) -> (tail : Transitions last final) ->
  appendTransitions front (MoreTransitions internal (MoreTransitions birthEdge tail)) = tape ->
  transitionAction birthEdge = OInsert root Root component ->
  rootInputAtSource name key world error value nameEq (transitionAction internal) first = False ->
  rootDeclaredProvisionsFree name key world error value keyEq component first = True ->
  rootDeclaredProvisionsFree name key world error value keyEq component middle = True ->
  Not (CanonicalInputPlacement name key world error value nameEq keyEq support order reference tape)
r258LaterRootPlacementBlocked {name} {key} {world} {error} {value} nameEq keyEq root component {middle} {last}
    tape front internal birthEdge tail split labelled nonRoot firstFree middleFree placement =
  deny (rootGenerationEarliestAvailable placement
    (MkLocatedActionOccurrence middle last (appendTransitions front (MoreTransitions internal NoTransitions)) birthEdge tail labelled
      (trans (appendTransitionsAssociative front (MoreTransitions internal NoTransitions) (MoreTransitions birthEdge tail)) split)))
  where
    0 deny : EarliestAvailableRootBirth name key world error value nameEq keyEq tape root component
      (MkLocatedActionOccurrence middle last (appendTransitions front (MoreTransitions internal NoTransitions)) birthEdge tail labelled
        (trans (appendTransitionsAssociative front (MoreTransitions internal NoTransitions) (MoreTransitions birthEdge tail)) split)) -> Void
    deny earliest = case trans
      (sym (trans (r258CutBeforeLastCell nameEq keyEq component front internal (rootAvailabilityTrail earliest))
        (rewrite firstFree in rewrite nonRoot in rewrite middleFree in Refl)))
      (noEarlierCompatibleRootCut earliest (transitionCount front)
        (replace {p = LT (transitionCount front)} (sym (transitionPrefixLength front internal)) (LTESucc reflexive))) of
      Refl impossible

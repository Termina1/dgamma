module DGamma.L2R51RouteCrossing

import Builtin
import Prelude.Basics
import Prelude.Types
import Data.DPair
import Data.List
import Decidable.Equality
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.L2R30ReleaseRoutes
import DGamma.L2R51RemovalDiamond

%default total
%unbound_implicits off

||| Native split of both supplied routes at the crossed pair. The two
||| suffixes are checked at independent endpoints, not cast from one
||| another. This does not claim an AdjacentSwapResult for a whole trace.
public export
record LocatedReleaseCrossing (name, key, world, error : Type) (value : key -> Type)
  (ne : DecEq name) (ke : DecEq key) (a, b : name)
  {0 start, originalEnd, returnedEnd : SystemState name key value world error}
  (0 original : Transitions start originalEnd) (0 returned : Transitions start returnedEnd) where
  constructor MkLocatedReleaseCrossing
  0 originalMiddle : SystemState name key value world error
  0 originalAfterPair : SystemState name key value world error
  0 firstRemove : Transition start originalMiddle
  0 secondRemove : Transition originalMiddle originalAfterPair
  0 firstRemoveAction : transitionAction firstRemove = ORemove a
  0 secondRemoveAction : transitionAction secondRemove = ORemove b
  0 firstRemoveTag : transitionTag firstRemove = ORemoveTag
  0 secondRemoveTag : transitionTag secondRemove = ORemoveTag
  0 removalDiamond : LocalRelationalDiamond name key world error value ne ke firstRemove secondRemove
  0 rootsAfterOriginal : Transitions originalAfterPair originalEnd
  0 rootsAfterReturned : Transitions (swappedFinal removalDiamond) returnedEnd
  0 originalReleaseSplit : original = MoreTransitions firstRemove (MoreTransitions secondRemove rootsAfterOriginal)
  0 returnedReleaseSplit : returned = MoreTransitions (movedRight removalDiamond) (MoreTransitions (movedLeft removalDiamond) rootsAfterReturned)

||| Read both actual checked removals out of each input route. The
||| returned suffix is the one in the input, transported only along the
||| very pair produced by the diamond. The list-order commute proof is
||| internal to checkedRemovalDiamond.
export
0 locateReleaseCrossing : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (ambient : world) ->
  (rows : Registry name key value world error) -> (a, b : name) -> (0 apart : Not (a = b)) ->
  {roots : List (name, Component key value world error)} ->
  {endL, endR : SystemState name key value world error} ->
  (left : ReleaseRoute {name} {key} {world} {error} {value} ne ke ambient rows [a,b] roots endL) ->
  (right : ReleaseRoute {name} {key} {world} {error} {value} ne ke ambient rows [b,a] roots endR) ->
  LocatedReleaseCrossing name key world error value ne ke a b (releaseRouteTrace left) (releaseRouteTrace right)
locateReleaseCrossing {name} {key} {world} {error} {value} ne ke ambient rows a b apart {endL} {endR}
    (ReleaseStep _ ab1 (ReleaseStep _ ab2 (ReleasesDone rootsL)))
    (ReleaseStep _ ba1 (ReleaseStep _ ba2 (ReleasesDone rootsR))) =
  case checkedRemovalDiamond ne ke ambient rows a b apart ab1 ab2 ba1 ba2 of
    (d ** exact) => package d (moveTail _ _ exact (rootRouteTrace rootsR))
  where
    0 start : SystemState name key value world error
    start = MkSystemState ambient rows
    0 midL : SystemState name key value world error
    midL = MkSystemState ambient (deleteBinding @{ne} a rows)
    0 cutL : SystemState name key value world error
    cutL = MkSystemState ambient (deleteBinding @{ne} b (deleteBinding @{ne} a rows))
    0 midR : SystemState name key value world error
    midR = MkSystemState ambient (deleteBinding @{ne} b rows)
    0 cutR : SystemState name key value world error
    cutR = MkSystemState ambient (deleteBinding @{ne} a (deleteBinding @{ne} b rows))
    0 first : Transition start midL
    first = Fired {before = start} {afterState = midL} ne ke (ORemove a) ORemoveTag ab1
    0 second : Transition midL cutL
    second = Fired {before = midL} {afterState = cutL} ne ke (ORemove b) ORemoveTag ab2
    0 returnedFirst : Transition start midR
    returnedFirst = Fired {before = start} {afterState = midR} ne ke (ORemove b) ORemoveTag ba1
    0 returnedSecond : Transition midR cutR
    returnedSecond = Fired {before = midR} {afterState = cutR} ne ke (ORemove a) ORemoveTag ba2
    0 returnRoute : Transitions start endR
    returnRoute = MoreTransitions returnedFirst (MoreTransitions returnedSecond (rootRouteTrace rootsR))
    0 moveTail : (left, right : (s : SystemState name key value world error ** Transitions start s)) ->
      (0 eq : left = right) -> (tail : Transitions (DPair.fst right) endR) ->
      (carried : Transitions (DPair.fst left) endR **
        appendTransitions (DPair.snd left) carried = appendTransitions (DPair.snd right) tail)
    moveTail left right eq tail = replace
      {p = \pair => (carried : Transitions (DPair.fst pair) endR **
        appendTransitions (DPair.snd pair) carried = appendTransitions (DPair.snd right) tail)}
      (sym eq) (tail ** Refl)
    0 package : (d : LocalRelationalDiamond name key world error value ne ke first second) ->
      (carried : Transitions (swappedFinal d) endR **
        MoreTransitions (movedRight d) (MoreTransitions (movedLeft d) carried) = returnRoute) ->
      LocatedReleaseCrossing name key world error value ne ke a b
        (MoreTransitions first (MoreTransitions second (rootRouteTrace rootsL))) returnRoute
    package d (carried ** exact) = MkLocatedReleaseCrossing midL cutL first second
      Refl Refl Refl Refl d (rootRouteTrace rootsL) carried Refl (sym exact)

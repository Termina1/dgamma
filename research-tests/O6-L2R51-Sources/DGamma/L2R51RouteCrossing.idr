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

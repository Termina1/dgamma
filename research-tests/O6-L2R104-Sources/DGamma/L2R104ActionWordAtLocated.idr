module DGamma.L2R104ActionWordAtLocated

import Data.List
import Data.Maybe
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.L2R75NativeRequests
import DGamma.L2R104NativeActionWord
import DGamma.L2R104WordAt

%default total
%unbound_implicits off

||| Read the occurrence's actual label at its actual ordinal.
export
0 actionWordAtLocated : {name, key, world, error : Type} -> {value : key -> Type} ->
  {0 start, end : SystemState name key value world error} -> {0 tape : Transitions start end} ->
  (label : Action name key value world error) -> (site : LocatedActionOccurrence label tape) ->
  wordAt (locatedActionOrdinal site) (nativeActionWord tape) = Just label
actionWordAtLocated label site =
  replace {p = \run => wordAt (locatedActionOrdinal site) (nativeActionWord run) = Just label}
    (actionOccurrenceDecomposition site)
    (fromSplit (beforeActionOccurrence site) (locatedTransition site) (afterActionOccurrence site) (locatedAction site))
  where
    0 fromSplit : {0 a, b, c, z : SystemState name key value world error} ->
      (front : Transitions a b) -> (edge : Transition b c) -> (tail : Transitions c z) ->
      (0 atEdge : transitionAction edge = label) ->
      wordAt (transitionCount front) (nativeActionWord (appendTransitions front (MoreTransitions edge tail))) = Just label
    fromSplit NoTransitions (Fired ne ke action tag checked) tail atEdge = cong Just atEdge
    fromSplit (MoreTransitions (Fired ne ke action tag checked) rest) edge tail atEdge = fromSplit rest edge tail atEdge

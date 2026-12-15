module DGamma.L2R73SourceAtSameSlot

import Builtin
import Prelude.Types
import Prelude.Basics
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP3
import DGamma.L2R32PhysicalCuts
import DGamma.L2R69LocatedSuffixCoordinate
import Data.Nat

%default total
%unbound_implicits off

||| Same physical slot on one native tape gives the same source. Place the
||| query in the suffix at the known cut: its between-prefix has length 0.
||| This is state equality from native split geometry, not an action-word
||| equality or a comparison of independently compiled fiber functions.
export
0 sourceAtSameSlot : {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, last : SystemState name key value world error} -> {run : Transitions first last} ->
  {knownAction, queryAction : Action name key value world error} ->
  (known : LocatedActionOccurrence knownAction run) -> (query : LocatedActionOccurrence queryAction run) ->
  (0 same : locatedActionOrdinal query = locatedActionOrdinal known) -> actionBeforeState query = actionBeforeState known
sourceAtSameSlot {name} {key} {world} {error} {value} {first} {last} {queryAction}
    (MkLocatedActionOccurrence source target past edge tail actual split) query same =
  atPrefix past (MoreTransitions edge tail) split query same
  where
    0 noExtra : (start, width : Nat) -> (0 exact : start + width = start) -> width = Z
    noExtra Z width exact = exact
    noExtra (S start) width exact = noExtra start width (injective exact)

    0 emptyEnds : {a, b : SystemState name key value world error} -> (between : Transitions a b) ->
      (0 width : transitionCount between = Z) -> b = a
    emptyEnds NoTransitions width = Refl
    emptyEnds (MoreTransitions _ _) Refl impossible

    0 atPrefix : {cut : SystemState name key value world error} -> {whole : Transitions first last} ->
      (pre : Transitions first cut) -> (post : Transitions cut last) ->
      (0 joined : appendTransitions pre post = whole) -> (occ : LocatedActionOccurrence queryAction whole) ->
      (0 atCut : locatedActionOrdinal occ = transitionCount pre) -> actionBeforeState occ = cut
    atPrefix pre post Refl occ atCut =
      case locatedSuffixCoordinate pre post occ (replace {p = LTE (transitionCount pre)} (sym atCut) reflexive) of
        (site ** counted) => emptyEnds (between site)
          (noExtra (transitionCount pre) (transitionCount (between site)) (trans (sym counted) atCut))

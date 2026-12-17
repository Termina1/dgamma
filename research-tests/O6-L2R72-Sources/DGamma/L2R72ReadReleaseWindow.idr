module DGamma.L2R72ReadReleaseWindow

import Data.DPair
import Data.List
import Data.List.Elem
import Data.Nat
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.L2R6ForcedScan
import DGamma.L2R22SelectedObservations

%default total
%unbound_implicits off

||| Decode a bounded scan member into the actual physical occurrence and
||| true release guard at its source. Fuel is measured in transitions.
export
0 readReleaseWindow : {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, last : SystemState name key value world error} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (comp : Component key value world error) ->
  (offset, fuel : Nat) -> (run : Transitions first last) -> (slot : Nat) ->
  (0 member : Elem slot (nativeReleaseWindow ne ke comp offset fuel run)) ->
  (label : Action name key value world error ** hit : LocatedActionOccurrence label run **
    (slot = offset + locatedActionOrdinal hit, LT (locatedActionOrdinal hit) fuel,
      ownChildReleaseStep ne ke comp (actionBeforeState hit) label = True))
readReleaseWindow ne ke comp offset Z run slot member = absurd member
readReleaseWindow ne ke comp offset (S fuel) NoTransitions slot member = absurd member
readReleaseWindow {name} {key} {world} {error} {value} {first} ne ke comp offset (S fuel)
    (MoreTransitions {middle} step tail) slot member = test (ownChildReleaseStep ne ke comp first (transitionAction step)) Refl member
  where
    0 deeper : (at : Nat) -> (0 inTail : Elem at (nativeReleaseWindow ne ke comp (S offset) fuel tail)) ->
      (label : Action name key value world error ** hit : LocatedActionOccurrence label (MoreTransitions step tail) **
        (at = offset + locatedActionOrdinal hit, LT (locatedActionOrdinal hit) (S fuel),
          ownChildReleaseStep ne ke comp (actionBeforeState hit) label = True))
    deeper at inTail = case readReleaseWindow ne ke comp (S offset) fuel tail at inTail of
      (label ** MkLocatedActionOccurrence source target past edge rest exact split ** (atTail, bounded, hit)) =>
        (label ** MkLocatedActionOccurrence source target (MoreTransitions step past) edge rest exact
          (cong (MoreTransitions step) split) ** (trans atTail (plusSuccRightSucc offset (transitionCount past)), LTESucc bounded, hit))

    0 headOrTail : (at : Nat) ->
      (0 accepted : ownChildReleaseStep ne ke comp first (transitionAction step) = True) ->
      (0 found : Elem at (offset :: nativeReleaseWindow ne ke comp (S offset) fuel tail)) ->
      (label : Action name key value world error ** hit : LocatedActionOccurrence label (MoreTransitions step tail) **
        (at = offset + locatedActionOrdinal hit, LT (locatedActionOrdinal hit) (S fuel),
          ownChildReleaseStep ne ke comp (actionBeforeState hit) label = True))
    headOrTail _ accepted Here = (transitionAction step **
      MkLocatedActionOccurrence first middle NoTransitions step tail Refl Refl **
        (sym (plusZeroRightNeutral offset), LTESucc LTEZero, accepted))
    headOrTail at accepted (There later) = deeper at later

    0 test : (flag : Bool) -> (0 observed : ownChildReleaseStep ne ke comp first (transitionAction step) = flag) ->
      (0 found : Elem slot (nativeReleaseWindow ne ke comp offset (S fuel) (MoreTransitions step tail))) ->
      (label : Action name key value world error ** hit : LocatedActionOccurrence label (MoreTransitions step tail) **
        (slot = offset + locatedActionOrdinal hit, LT (locatedActionOrdinal hit) (S fuel),
          ownChildReleaseStep ne ke comp (actionBeforeState hit) label = True))
    test False observed found = deeper slot (replace {p = Elem slot} actual found)
      where
        0 actual : nativeReleaseWindow ne ke comp offset (S fuel) (MoreTransitions step tail) =
          nativeReleaseWindow ne ke comp (S offset) fuel tail
        actual = rewrite observed in Refl
    test True observed found = headOrTail slot observed (replace {p = Elem slot} actual found)
      where
        0 actual : nativeReleaseWindow ne ke comp offset (S fuel) (MoreTransitions step tail) =
          offset :: nativeReleaseWindow ne ke comp (S offset) fuel tail
        actual = rewrite observed in Refl

module DGamma.R245TwoStableRootOccurrences

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.Metatheory
import DGamma.CP5O19StableRootsSpike
import Data.List
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

||| A native root-tape observation of two roots yields actual ordered
||| occurrences in its own global tape. The distance may include internal
||| cells; neither whole-word equality nor labels fix absolute ordinals.
public export
0 r245TwoStableRootOccurrences :
  {name, key, world, error : Type} -> {value : key -> Type} -> {nameEq : DecEq name} ->
  {first, last : SystemState name key value world error} -> {trace : Transitions first last} ->
  {firstInput, secondInput : Action name key value world error} ->
  StableRootTape nameEq trace [firstInput, secondInput] ->
  (firstHit : LocatedActionOccurrence firstInput trace ** secondHit : LocatedActionOccurrence secondInput trace **
    (RootOrchestrationStep nameEq (locatedTransition firstHit), RootOrchestrationStep nameEq (locatedTransition secondHit),
      LT (locatedActionOrdinal firstHit) (locatedActionOrdinal secondHit)))
r245TwoStableRootOccurrences (TapeExternal {before} {middle} step rest root tail) =
  case firstRootFromTape tail of
    MkStableFirstRoot (MkLocatedActionOccurrence from to rootFront edge suffix exact split) external _ =>
      (MkLocatedActionOccurrence before middle NoTransitions step rest Refl Refl **
       MkLocatedActionOccurrence from to (MoreTransitions step rootFront) edge suffix exact (cong (MoreTransitions step) split) **
       (root, external, LTESucc LTEZero))
r245TwoStableRootOccurrences (TapeInternal step rest closed tail) =
  case r245TwoStableRootOccurrences tail of
    (MkLocatedActionOccurrence firstFrom firstTo firstPrefix firstEdge firstSuffix firstExact firstSplit **
      MkLocatedActionOccurrence secondFrom secondTo secondPrefix secondEdge secondSuffix secondExact secondSplit **
      (firstExternal, secondExternal, ordered)) =>
      (MkLocatedActionOccurrence firstFrom firstTo (MoreTransitions step firstPrefix) firstEdge firstSuffix firstExact
        (cong (MoreTransitions step) firstSplit) **
       MkLocatedActionOccurrence secondFrom secondTo (MoreTransitions step secondPrefix) secondEdge secondSuffix secondExact
        (cong (MoreTransitions step) secondSplit) **
       (firstExternal, secondExternal, LTESucc ordered))

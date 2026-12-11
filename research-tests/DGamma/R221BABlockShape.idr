module DGamma.R221BABlockShape

import DGamma.Calculus
import DGamma.CP3
import DGamma.Metatheory
import Data.Nat
import Data.List.Elem
import Data.Maybe
import Decidable.Equality

%default total
%unbound_implicits off

||| Make a native cut. The middle state and both segments come from the trace
||| constructor, not from an externally supplied state or a state cast.
public export
0 r221SplitNative :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, last : SystemState name key value world error} ->
  Nat -> (trace : Transitions first last) ->
  (middle : SystemState name key value world error **
    front : Transitions first middle ** back : Transitions middle last **
    appendTransitions front back = trace)
r221SplitNative {first} Z trace = (first ** NoTransitions ** trace ** Refl)
r221SplitNative {first} (S count) NoTransitions =
  (first ** NoTransitions ** NoTransitions ** Refl)
r221SplitNative (S count) (MoreTransitions step rest) =
  case r221SplitNative count rest of
    (middle ** front ** back ** exact) =>
      (middle ** MoreTransitions step front ** back ** cong (MoreTransitions step) exact)

||| Check lifecycle coverage by consuming the native edges in their order.
||| No correspondence with the AB action word or with synthetic cuts is used.
public export
0 r221CheckCoverage :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (order : List name) ->
  {first, last : SystemState name key value world error} ->
  (trace : Transitions first last) -> Maybe (LifecycleActorsCovered order trace)
r221CheckCoverage nameEq order NoTransitions = Just LifecycleActorsCoveredEnd
r221CheckCoverage nameEq order (MoreTransitions step rest) =
  case r221CheckCoverage nameEq order rest of
    Nothing => Nothing
    Just tail => observed (isLifecycleAction (transitionAction step)) Refl tail
  where
    0 observed : (life : Bool) -> isLifecycleAction (transitionAction step) = life ->
      LifecycleActorsCovered order rest ->
      Maybe (LifecycleActorsCovered order (MoreTransitions step rest))
    observed False exact tail = Just (CoveredOrchestrationStep step rest exact tail)
    observed True exact tail = case isElem @{nameEq} (transitionActor step) order of
      No missing => Nothing
      Yes member => Just (CoveredLifecycleStep step rest exact member tail)

||| Both ranges include their opening and all attached controls: 0..7 from
||| start 2 precedes the first possible coordinate 10 of the next range.
export
0 r221TwoEpisodeRanges : (early, late : Nat) -> LTE (S early) 8 -> LTE (S late) 8 ->
  Not (2 + early = 10 + late)
r221TwoEpisodeRanges early late earlyBound lateBound exact =
  beyond 10 late (replace {p = \at => LTE (S at) 10} exact (LTESucc (LTESucc earlyBound)))
  where
    0 beyond : (floor, shift : Nat) -> LTE (S (floor + shift)) floor -> Void
    beyond Z shift LTEZero impossible
    beyond (S floor) shift (LTESucc earlier) = beyond floor shift earlier

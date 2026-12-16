module DGamma.L2R88OccurrenceEmitsOrdinal

import Data.List
import Data.List.Elem
import Decidable.Equality
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5AvailabilityAwarePlacement
import DGamma.L2R6ForcedScan
import DGamma.L2R9OrdinalScan
import DGamma.L2R26WordBirth
import DGamma.L2R32PrefixCausality
import DGamma.L2R88ReleaseGuardEmits

%default total
%unbound_implicits off

||| The exact native occurrence contributes its physical ordinal to R9.
||| Every earlier edge shifts the emission once, without changing its source.
export
0 occurrenceEmitsOrdinal : {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, final : SystemState name key value world error} -> {run : Transitions first final} ->
  {label : Action name key value world error} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (comp : Component key value world error) ->
  (trail : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value run) ->
  (hit : LocatedActionOccurrence label run) ->
  (0 guard : ownChildReleaseStep ne ke comp (actionBeforeState hit) label = True) ->
  Elem (locatedActionOrdinal hit) (releaseOrdinalScan ne ke comp trail)
occurrenceEmitsOrdinal {name} {key} {world} {error} {value} {first} {final} {run} ne ke comp trail
    (MkLocatedActionOccurrence source target front edge rest exact split) guard =
  replace {p = Elem (transitionCount front)}
    (trans (cong (\word => releaseOrdinalScan ne ke comp (nativeTrailOfChain word)) split)
      (sym (cong (releaseOrdinalScan ne ke comp) (nativeResearchTapeExact trail))))
    (follow front edge rest (replace {p = \op => ownChildReleaseStep ne ke comp source op = True} (sym exact) guard))
  where
    0 expectLater : {slot : Nat} -> (heads, tail : List Nat) ->
      (0 hit : Elem slot tail) -> Elem slot (heads ++ tail)
    expectLater [] tail hit = hit
    expectLater (_ :: more) tail hit = There (expectLater more tail hit)

    0 follow : {a, b, c : SystemState name key value world error} ->
      (before : Transitions a b) -> (event : Transition b c) -> (later : Transitions c final) ->
      (0 accepts : ownChildReleaseStep ne ke comp b (transitionAction event) = True) ->
      Elem (transitionCount before) (releaseOrdinalScan ne ke comp
        (nativeTrailOfChain (appendTransitions before (MoreTransitions event later))))
    follow {b} NoTransitions (Fired d1 d2 action tag checked) later accepts =
      rewrite releaseGuardEmits ne ke comp b action accepts in Here
    follow {a} (MoreTransitions (Fired d1 d2 action tag checked) earlier) event later accepts =
      expectLater (ordinalAtAction ne ke comp a action)
        (map S (releaseOrdinalScan ne ke comp (nativeTrailOfChain (appendTransitions earlier (MoreTransitions event later)))))
        (elemMap S (follow earlier event later accepts))

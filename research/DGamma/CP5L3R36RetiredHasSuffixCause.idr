module DGamma.CP5L3R36RetiredHasSuffixCause

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5RetirementHistorySpike
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| The converse needs a genuine initially unretired lookup, not an empty
||| whole trace: the production action frames traced backward from True
||| yield an actual retirement strictly inside the given suffix.
public export
0 l3r36RetiredHasSuffixCause :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  {first, end : SystemState name key value world error} ->
  (tape : Transitions first end) -> AlignedTransitions name key world error value nameEq keyEq tape ->
  (actor : name) -> (prior, finalCell : Fiber name key value world error) ->
  lookupFiber @{nameEq} actor (registry first) = Just prior -> retired prior = False ->
  lookupFiber @{nameEq} actor (registry end) = Just finalCell -> retired finalCell = True ->
  LocatedActionOccurrence (ORetire actor) tape
l3r36RetiredHasSuffixCause {name} {key} {world} {error} {value} nameEq keyEq {first} tape aligned
  actor prior finalCell atStart fresh atEnd applied =
    rawRetiredPropertyTrace name key world error value nameEq keyEq
      (\query => query = actor -> LocatedActionOccurrence (ORetire query) tape) tape tape aligned
      (\_, occurrence => occurrence) (\_, occurrence, _ => occurrence) rejectInitiallyRetired
      actor finalCell atEnd applied Refl
  where
    0 rejectInitiallyRetired : (query : name) -> (cell : Fiber name key value world error) ->
      lookupFiber @{nameEq} query (registry first) = Just cell -> retired cell = True ->
      query = actor -> LocatedActionOccurrence (ORetire query) tape
    rejectInitiallyRetired query cell found flagged same =
      case trans (sym fresh) (trans (cong retired (justInjective (trans (sym atStart)
        (trans (sym (cong (\n => lookupFiber @{nameEq} n (registry first)) same)) found)))) flagged) of
          Refl impossible

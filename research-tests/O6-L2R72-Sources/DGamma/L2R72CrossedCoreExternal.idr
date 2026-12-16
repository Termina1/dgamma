module DGamma.L2R72CrossedCoreExternal

import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3

%default total
%unbound_implicits off

||| Match the moved native Root after the old core and before the new core.
||| No skipped transition is identified by its label alone: the two blocks
||| have independent source-specific NoRootOrchestration evidence.
export
0 crossedCoreExternal : {name, key, world, error : Type} -> {value : key -> Type} ->
  {a, b, c, d, oldEnd, newEnd : SystemState name key value world error} ->
  (ne : DecEq name) -> (label : Action name key value world error) ->
  (oldCore : Transitions a b) -> (newCore : Transitions c d) ->
  (0 oldInternal : NoRootOrchestration ne oldCore) -> (0 newInternal : NoRootOrchestration ne newCore) ->
  {oldSuffixStart : SystemState name key value world error} ->
  (late : Transition b oldSuffixStart) -> (early : Transition a c) ->
  (0 oldLabel : transitionAction late = label) -> (0 newLabel : transitionAction early = label) ->
  (0 lateRoot : RootOrchestrationStep ne late) -> (0 earlyRoot : RootOrchestrationStep ne early) ->
  (oldTail : Transitions oldSuffixStart oldEnd) -> (newTail : Transitions d newEnd) ->
  SameExternalOrchestration ne oldTail newTail ->
  SameExternalOrchestration ne (appendTransitions oldCore (MoreTransitions late oldTail))
    (MoreTransitions early (appendTransitions newCore newTail))
crossedCoreExternal {name} {key} {world} {error} {value} ne label oldCore newCore oldInternal newInternal
    late early oldLabel newLabel lateRoot earlyRoot oldTail newTail same =
  skipLeft oldInternal (MoreTransitions late oldTail)
    (MatchExternalInput label late oldTail lateRoot early (appendTransitions newCore newTail) earlyRoot oldLabel newLabel
      (skipRight newInternal newTail same))
  where
    0 skipLeft : {p, q, r, s, t : SystemState name key value world error} ->
      {front : Transitions p q} -> {other : Transitions s t} ->
      NoRootOrchestration ne front -> (rest : Transitions q r) -> SameExternalOrchestration ne rest other ->
      SameExternalOrchestration ne (appendTransitions front rest) other
    skipLeft NoRootOrchestrationEnd rest external = external
    skipLeft (NoRootOrchestrationStep edge tail internal later) rest external =
      SkipLeftInternal edge (appendTransitions tail rest) internal (skipLeft later rest external)

    0 skipRight : {p, q, r, s, t : SystemState name key value world error} ->
      {front : Transitions p q} -> {other : Transitions s t} ->
      NoRootOrchestration ne front -> (rest : Transitions q r) -> SameExternalOrchestration ne other rest ->
      SameExternalOrchestration ne other (appendTransitions front rest)
    skipRight NoRootOrchestrationEnd rest external = external
    skipRight (NoRootOrchestrationStep edge tail internal later) rest external =
      SkipRightInternal edge (appendTransitions tail rest) internal (skipRight later rest external)

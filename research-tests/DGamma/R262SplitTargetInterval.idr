module DGamma.R262SplitTargetInterval

import DGamma.Calculus
import DGamma.CP3
import DGamma.Metatheory
import DGamma.CP5O19CartesianCursorSpike
import DGamma.R239PhysicalTail
import DGamma.R258RootCursor
import DGamma.R259PhysicalWord
import DGamma.R259RootRun
import DGamma.R261TargetInterval
import DGamma.R262ConsumeTargetWord
import DGamma.R262TargetCut
import DGamma.R262WordToHead
import Decidable.Equality

%default total
%unbound_implicits off

||| Take the first measured occurrence's actual before-prefix at k, then
||| consume the real suffix on this terminal cursor. The end marker is
||| the cursor's own measured pending root, not a search for a root name.
public export
0 r262SplitTargetInterval : {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} -> {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {initial, final : SystemState name key value world error} -> {source : Transitions initial final} ->
  {root : name} -> {component : Component key value world error} -> {origin, position, fuel : Nat} ->
  {packet : R258RootCursor name key world error value protocol nameEq keyEq source root component origin position} ->
  {run : R259RootRun fuel packet} -> {request : Action name key value world error} -> {tag : RuleTag} ->
  {rest : List (Action name key value world error, RuleTag)} ->
  (interval : R261TargetInterval ((request, tag) :: rest) run) ->
  R262TargetCut (cursorTrace (rootCursor (targetRootCursor interval))) position ((request, tag) :: rest) root component
r262SplitTargetInterval {position} interval = fromFirst (targetActivation interval)
  where
    0 fromFirst : R259PhysicalWord (cursorTrace (rootCursor (targetRootCursor interval))) position ((request, tag) :: rest) ->
      R262TargetCut (cursorTrace (rootCursor (targetRootCursor interval))) position ((request, tag) :: rest) root component
    fromFirst (R259PhysicalCons site later) =
      case r262ConsumeTargetWord (cursorTrace (rootCursor (targetRootCursor interval)))
        (beforeActionOccurrence (actualOccurrence site))
        (MoreTransitions (locatedTransition (actualOccurrence site)) (afterActionOccurrence (actualOccurrence site)))
        (actionOccurrenceDecomposition (actualOccurrence site)) position (actualOrdinal site)
        (R259PhysicalCons site later) (targetPendingRoot interval) of
        MkR262WordToHead stop after consumed pendingEdge remaining labels pendingAction pendingRule exact =>
          MkR262TargetCut (actionBeforeState (actualOccurrence site)) stop after
            (beforeActionOccurrence (actualOccurrence site)) consumed pendingEdge remaining
            (actualOrdinal site) labels pendingAction pendingRule
            (trans (cong (appendTransitions (beforeActionOccurrence (actualOccurrence site))) exact)
              (actionOccurrenceDecomposition (actualOccurrence site)))

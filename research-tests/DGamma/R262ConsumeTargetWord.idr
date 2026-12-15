module DGamma.R262ConsumeTargetWord

import DGamma.Calculus
import DGamma.CP3
import DGamma.Metatheory
import DGamma.CP5O19SurfaceSpike
import DGamma.R239PhysicalTail
import DGamma.R240SealedHead
import DGamma.R259PhysicalWord
import DGamma.R262HeadAtCut
import DGamma.R262NativeWord
import DGamma.R262WordToHead
import Data.List
import Data.Nat

%default total
%unbound_implicits off

||| Descend through the actual dependent suffix, checking every head at
||| the growing prefix count. At the word's width, read the pending head
||| at its measured coordinate without consuming any edge after it.
public export
0 r262ConsumeTargetWord : {name, key, world, error : Type} -> {value : key -> Type} ->
  {initial, cut, final : SystemState name key value world error} ->
  (tape : Transitions initial final) -> (front : Transitions initial cut) ->
  (suffix : Transitions cut final) -> appendTransitions front suffix = tape ->
  (position : Nat) -> transitionCount front = position ->
  {word : List (Action name key value world error, RuleTag)} ->
  R259PhysicalWord tape position word ->
  {next : Action name key value world error} -> {nextTag : RuleTag} ->
  R239MeasuredSite next nextTag (position + length word) tape ->
  R262WordToHead suffix word next nextTag
r262ConsumeTargetWord {cut} {next} {nextTag} tape front suffix exact position count R259PhysicalNil pending =
  case r262HeadAtCut tape front suffix exact position count
    (replace {p = \at => R239MeasuredSite next nextTag at tape} (plusZeroRightNeutral position) pending) of
    (MkR240SuffixHead after edge rest split action ** rule) =>
      MkR262WordToHead cut after NoTransitions edge rest R262NativeEnd action rule split
r262ConsumeTargetWord {next} {nextTag} tape front suffix exact position count
    (R259PhysicalCons {rest = tailWord} site later) pending =
  case r262HeadAtCut tape front suffix exact position count site of
    (MkR240SuffixHead _ edge rest split action ** rule) =>
      case r262ConsumeTargetWord tape (appendTransitions front (MoreTransitions edge NoTransitions)) rest
        (trans (appendTransitionsAssociative front (MoreTransitions edge NoTransitions) rest)
          (trans (cong (appendTransitions front) split) exact))
        (S position) (trans (transitionPrefixLength front edge) (cong S count)) later
        (replace {p = \at => R239MeasuredSite next nextTag at tape}
          (sym (plusSuccRightSucc position (length tailWord))) pending) of
        MkR262WordToHead stop after consumed pendingEdge remaining labels pendingAction pendingRule tailExact =>
          MkR262WordToHead stop after (MoreTransitions edge consumed) pendingEdge remaining
            (R262NativeStep edge consumed action rule labels) pendingAction pendingRule
            (trans (cong (MoreTransitions edge) tailExact) split)

module DGamma.R266JudgeCoreHead

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5O19CartesianCursorSpike
import DGamma.CP5O19ExpandedControlReplaySpike
import DGamma.R239PhysicalTail
import DGamma.R240SealedHead
import DGamma.R258RootCursor
import DGamma.R264CoreCell
import DGamma.R265ObservePairGuard
import DGamma.R265PostFinishCell
import DGamma.R265ReachedVerdict
import DGamma.R266FromOrchestration
import DGamma.R266JudgeActivation
import DGamma.R266NativeAdvance
import DGamma.R266PairRefusal
import Decidable.Equality

%default total
%unbound_implicits off

||| Use source grammar only to choose the route and keep the request.
||| The lifecycle branch checks the current native head, and the O/O
||| branch obtains control rows independently at its reached cut.
public export
0 r266JudgeCoreHead : {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} -> {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {initial, final, start, end : SystemState name key value world error} -> {source : Transitions initial final} ->
  {root, owner : name} -> {component : Component key value world error} -> {origin, position : Nat} ->
  (old : R258RootCursor name key world error value protocol nameEq keyEq source root component origin position) ->
  {edge : Transition start end} -> R264CoreCell nameEq keyEq owner edge ->
  R239MeasuredSite (transitionAction edge) (transitionTag edge) (S position) (cursorTrace (rootCursor old)) ->
  (head : R240SuffixHead (afterActionOccurrence (actualOccurrence (rootSite old))) (transitionAction edge)) ->
  transitionTag (suffixHead head) = transitionTag edge ->
  Either (R266PairRefusal nameEq keyEq root owner (actionBeforeState (actualOccurrence (rootSite old))) (suffixHead head))
    (R266NativeAdvance old head)
r266JudgeCoreHead {nameEq} {keyEq} {root} {owner} old {edge} role site head tag = case role of
  R264CoreLife _ _ => r266JudgeActivation owner old head
  R264CoreChildRegistration child payload row => orchestration (R265InsertCell child payload row)
  R264CoreChildControl child LocalRetire row => orchestration (R265RetireCell child row)
  R264CoreChildControl child LocalRemove row => orchestration (R265RemoveCell child row)
  where
    0 orchestration : R265PostFinishCell nameEq keyEq owner edge ->
      Either (R266PairRefusal nameEq keyEq root owner (actionBeforeState (actualOccurrence (rootSite old))) (suffixHead head))
        (R266NativeAdvance old head)
    orchestration role = r266FromOrchestration old
      (MkR265ReachedVerdict site head tag (r265ObservePairGuard old role head))

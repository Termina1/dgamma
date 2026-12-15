module DGamma.R266JudgeActivation

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5O19CartesianCursorSpike
import DGamma.R239PhysicalTail
import DGamma.R240SealedHead
import DGamma.R258RootCursor
import DGamma.R259TryPair
import DGamma.R260CursorPairSplit
import DGamma.R266FromActivation
import DGamma.R266NativeAdvance
import DGamma.R266PairRefusal
import Decidable.Equality

%default total
%unbound_implicits off

||| Inspect the actual reached lifecycle edge, after the current root;
||| r259TryPair tests the early action at the current pre-root cut.
||| No initial-Active hypothesis is used on this route.
public export
0 r266JudgeActivation : {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} -> {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {initial, final : SystemState name key value world error} -> {source : Transitions initial final} ->
  {root : name} -> (owner : name) -> {component : Component key value world error} -> {origin, position : Nat} ->
  (old : R258RootCursor name key world error value protocol nameEq keyEq source root component origin position) ->
  {request : Action name key value world error} ->
  (head : R240SuffixHead (afterActionOccurrence (actualOccurrence (rootSite old))) request) ->
  Either (R266PairRefusal nameEq keyEq root owner (actionBeforeState (actualOccurrence (rootSite old))) (suffixHead head))
    (R266NativeAdvance old head)
r266JudgeActivation {protocol} {nameEq} {keyEq} {root} owner {component} old head =
  case r259TryPair protocol nameEq keyEq (cursorTrace (rootCursor old))
    (actionBeforeState (actualOccurrence (rootSite old))) (actionAfterState (actualOccurrence (rootSite old)))
    (beforeActionOccurrence (actualOccurrence (rootSite old))) (locatedTransition (actualOccurrence (rootSite old)))
    (suffixHead head) (suffixRest head) (r260CursorPairSplit old (suffixHead head) (suffixRest head) (suffixSplit head))
    (cursorBundle (rootCursor old)) root component (locatedAction (actualOccurrence (rootSite old))) of
      Left refused => Left (R266ActivationRefused refused)
      Right node => Right (r266FromActivation old head node)

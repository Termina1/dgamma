module DGamma.R272StoppedHead

import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5O19CartesianCursorSpike
import DGamma.R239PhysicalTail
import DGamma.R240SealedHead
import DGamma.R258RootCursor
import DGamma.R266PairRefusal
import DGamma.R266ResidualTerminal

%default total
%unbound_implicits off

||| Evidence retained from a real WidthStop, not a chosen refusal on a
||| different tape. Its head is immediately to the right of that root.
public export
record R272StoppedHead
  {name, key, world, error : Type} {value : key -> Type}
  {protocol : RegistrationProtocol key value world error} {nameEq : DecEq name} {keyEq : DecEq key}
  {initial, final : SystemState name key value world error} {source : Transitions initial final}
  {root : name} {component : Component key value world error} {origin, at : Nat}
  {old : R258RootCursor name key world error value protocol nameEq keyEq source root component origin at}
  (owner : name) (terminal : R266ResidualTerminal old) where
  constructor MkR272StoppedHead
  stoppedRequest : Action name key value world error
  stoppedTag : RuleTag
  nativeStoppedHead : R240SuffixHead (afterActionOccurrence (actualOccurrence (rootSite (terminalRoot terminal)))) stoppedRequest
  0 nativeStoppedTag : transitionTag (suffixHead nativeStoppedHead) = stoppedTag
  0 nativeStoppedSite : R239MeasuredSite stoppedRequest stoppedTag (S (residualEndAt terminal)) (cursorTrace (rootCursor (terminalRoot terminal)))
  0 nativeStoppedReason : R266PairRefusal nameEq keyEq root owner
    (actionBeforeState (actualOccurrence (rootSite (terminalRoot terminal)))) (suffixHead nativeStoppedHead)

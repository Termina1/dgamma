module DGamma.R259HeadLicense

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5O19CartesianCursorSpike
import DGamma.R239PhysicalTail
import DGamma.R258RootCursor
import DGamma.R259ActivationKind
import Decidable.Equality

%default total
%unbound_implicits off

||| Evidence about an actual head, not an independently chosen successor.
||| `licensedChecked` is specifically before the current pending root.
public export
record R259HeadLicense
  {name, key, world, error : Type} {value : key -> Type}
  {protocol : RegistrationProtocol key value world error} {nameEq : DecEq name} {keyEq : DecEq key}
  {initial, final : SystemState name key value world error} {source : Transitions initial final}
  {root : name} {component : Component key value world error} {origin, position : Nat}
  (packet : R258RootCursor name key world error value protocol nameEq keyEq source root component origin position)
  (request : Action name key value world error) (tag : RuleTag) where
  constructor MkR259HeadLicense
  licenseAfter : SystemState name key value world error
  licenseEdge : Transition (actionAfterState (actualOccurrence (rootSite packet))) licenseAfter
  licenseRest : Transitions licenseAfter (cursorFinal (rootCursor packet))
  0 licensedSplit : MoreTransitions licenseEdge licenseRest = afterActionOccurrence (actualOccurrence (rootSite packet))
  0 licensedAction : transitionAction licenseEdge = request
  0 licensedTag : transitionTag licenseEdge = tag
  licensedKind : R259ActivationKind request tag
  0 licensedDistinct : Not (transitionActor licenseEdge = root)
  licenseEarly : SystemState name key value world error
  0 licensedChecked : checkedApplyAction @{nameEq} @{keyEq} request (actionBeforeState (actualOccurrence (rootSite packet))) =
    Just (tag, licenseEarly)

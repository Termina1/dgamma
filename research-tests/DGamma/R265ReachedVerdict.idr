module DGamma.R265ReachedVerdict

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5O19CartesianCursorSpike
import DGamma.R239PhysicalTail
import DGamma.R240SealedHead
import DGamma.R258RootCursor
import DGamma.R265GuardFailure
import DGamma.R265PairPermit
import Decidable.Equality

%default total
%unbound_implicits off

||| The measured absolute slot and the exact native pair split remain
||| together with the local verdict, on the same terminal tape.
public export
record R265ReachedVerdict
  {name, key, world, error : Type} {value : key -> Type}
  {protocol : RegistrationProtocol key value world error} {nameEq : DecEq name} {keyEq : DecEq key}
  {initial, final : SystemState name key value world error} {source : Transitions initial final}
  {root : name} {component : Component key value world error} {origin, position : Nat}
  (packet : R258RootCursor name key world error value protocol nameEq keyEq source root component origin position)
  (owner : name) (request : Action name key value world error) (tag : RuleTag) where
  constructor MkR265ReachedVerdict
  0 reachedNeighborSite : R239MeasuredSite request tag (S position) (cursorTrace (rootCursor packet))
  reachedNativeHead : R240SuffixHead (afterActionOccurrence (actualOccurrence (rootSite packet))) request
  0 reachedNativeRule : transitionTag (suffixHead reachedNativeHead) = tag
  pairGuardVerdict : Either
    (R265GuardFailure nameEq keyEq root owner (actionBeforeState (actualOccurrence (rootSite packet))) (suffixHead reachedNativeHead))
    (R265PairPermit nameEq keyEq root owner (actionBeforeState (actualOccurrence (rootSite packet))) (suffixHead reachedNativeHead))

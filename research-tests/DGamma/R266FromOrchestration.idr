module DGamma.R266FromOrchestration

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5O19CartesianCursorSpike
import DGamma.R239PhysicalTail
import DGamma.R240SealedHead
import DGamma.R258RootCursor
import DGamma.R265AppliedGuard
import DGamma.R265ApplyVerdict
import DGamma.R265GuardFailure
import DGamma.R265PairPermit
import DGamma.R265ReachedVerdict
import DGamma.R265SealedStep
import DGamma.R266NativeAdvance
import DGamma.R266PairRefusal
import Decidable.Equality

%default total
%unbound_implicits off

||| Use the R265 verdict consumer unchanged. In its success branch take
||| the exact cursor returned by C08/C10, not a separately seeded tape.
public export
0 r266FromOrchestration : {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} -> {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {initial, final : SystemState name key value world error} -> {source : Transitions initial final} ->
  {root, owner : name} -> {component : Component key value world error} -> {origin, position : Nat} ->
  (old : R258RootCursor name key world error value protocol nameEq keyEq source root component origin position) ->
  {request : Action name key value world error} -> {tag : RuleTag} ->
  (verdict : R265ReachedVerdict old owner request tag) ->
  Either (R266PairRefusal nameEq keyEq root owner (actionBeforeState (actualOccurrence (rootSite old)))
    (suffixHead (reachedNativeHead verdict))) (R266NativeAdvance old (reachedNativeHead verdict))
r266FromOrchestration {nameEq} {keyEq} {root} {owner} old verdict = use (r265ApplyVerdict old verdict)
  where
    0 use : {seen : Either
      (R265GuardFailure nameEq keyEq root owner (actionBeforeState (actualOccurrence (rootSite old)))
        (suffixHead (reachedNativeHead verdict)))
      (R265PairPermit nameEq keyEq root owner (actionBeforeState (actualOccurrence (rootSite old)))
        (suffixHead (reachedNativeHead verdict)))} ->
      R265AppliedGuard old owner (reachedNativeHead verdict) seen ->
      Either (R266PairRefusal nameEq keyEq root owner (actionBeforeState (actualOccurrence (rootSite old)))
        (suffixHead (reachedNativeHead verdict))) (R266NativeAdvance old (reachedNativeHead verdict))
    use (R265StoppedHere refused) = Left (R266OrchestrationRefused refused)
    use (R265AdvancedHere node next native more) = Right (MkR266NativeAdvance (sealedDiamond node) (sealedReplay node) next native more)

module DGamma.R269OrchestrationSweep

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

import DGamma.R265NextPending
import DGamma.R266FromOrchestration
import DGamma.R269AdvanceVerdict
import DGamma.R269Sweep

%default total
%unbound_implicits off

||| Inspect the actual guard value in the indexed verdict. Right uses
||| the R265 native cursor and the same one-node extension with Done.
public export
0 r269OrchestrationSweep : {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} -> {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {initial, final : SystemState name key value world error} -> {source : Transitions initial final} ->
  {root, owner : name} -> {component : Component key value world error} -> {origin, position : Nat} ->
  (old : R258RootCursor name key world error value protocol nameEq keyEq source root component origin position) ->
  {request : Action name key value world error} -> {tag : RuleTag} ->
  (verdict : R265ReachedVerdict old owner request tag) ->
  R269AdvanceVerdict (r266FromOrchestration old verdict)
r269OrchestrationSweep old (MkR265ReachedVerdict site head tag (Left failure)) = ()
r269OrchestrationSweep old (MkR265ReachedVerdict site head tag (Right permit)) =
  R269SweepStep (actualOrdinal (rootSite old)) R269SweepDone

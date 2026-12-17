module DGamma.R269AdvanceSweep

import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5O19CartesianCursorSpike
import DGamma.R239PhysicalTail
import DGamma.R240SealedHead
import DGamma.R258RootCursor
import DGamma.R259RootCrossing
import DGamma.R265ReachedVerdict
import DGamma.R266FromActivation
import DGamma.R266FromOrchestration
import DGamma.R266NativeAdvance
import DGamma.R266PairRefusal

import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.R269ActivationSweep
import DGamma.R269AdvanceAdmission
import DGamma.R269AdvanceVerdict
import DGamma.R269OrchestrationSweep
import DGamma.R269Sweep

%default total
%unbound_implicits off

||| Discharge the exact single-node law only for an admitted advance.
public export
0 r269AdvanceSweep : {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} -> {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {initial, final : SystemState name key value world error} -> {source : Transitions initial final} ->
  {root : name} -> {component : Component key value world error} -> {origin, position : Nat} ->
  {old : R258RootCursor name key world error value protocol nameEq keyEq source root component origin position} ->
  {request : Action name key value world error} ->
  {head : R240SuffixHead (afterActionOccurrence (actualOccurrence (rootSite old))) request} ->
  {advance : R266NativeAdvance old head} -> R269AdvanceAdmission advance ->
  R269Sweep position (S position) (nonEmptyToFiniteAdjacentSwapDerivation (oneExtension advance))
r269AdvanceSweep {old} {head} (R269AdmitActivation node) = r269ActivationSweep old head node
r269AdvanceSweep {old} (R269AdmitOrchestration {owner} verdict observed) =
  replace {p = \seen => R269AdvanceVerdict {owner} seen} observed (r269OrchestrationSweep old verdict)

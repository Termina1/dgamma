module DGamma.R265ApplyVerdict

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5O19CartesianCursorSpike
import DGamma.R239PhysicalTail
import DGamma.R240SealedHead
import DGamma.R258RootCursor
import DGamma.R265AppliedGuard
import DGamma.R265GuardFailure
import DGamma.R265NextPending
import DGamma.R265PairPermit
import DGamma.R265ReachedVerdict
import DGamma.R265SealedStep
import DGamma.R265SealPermitted
import Decidable.Equality

%default total
%unbound_implicits off

||| Only a Right from the actual guard invokes native replay. A Left
||| returns its original indexed reason without a fabricated move.
public export
0 r265ApplyVerdict : {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} -> {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {initial, final : SystemState name key value world error} -> {source : Transitions initial final} ->
  {root, owner : name} -> {component : Component key value world error} -> {origin, position : Nat} ->
  (packet : R258RootCursor name key world error value protocol nameEq keyEq source root component origin position) ->
  {request : Action name key value world error} -> {tag : RuleTag} ->
  (verdict : R265ReachedVerdict packet owner request tag) ->
  R265AppliedGuard packet owner (reachedNativeHead verdict) (pairGuardVerdict verdict)
r265ApplyVerdict {nameEq} {keyEq} {root} {owner} packet verdict = applySeen (pairGuardVerdict verdict)
  where
    0 finish : (permit : R265PairPermit nameEq keyEq root owner (actionBeforeState (actualOccurrence (rootSite packet)))
      (suffixHead (reachedNativeHead verdict))) -> (node : R265SealedStep packet (reachedNativeHead verdict)) ->
      R265AppliedGuard packet owner (reachedNativeHead verdict) (Right permit)
    finish permit node = case r265NextPending packet node of
      (next ** (native, extension)) => R265AdvancedHere node next native extension

    0 applySeen : (seen : Either
      (R265GuardFailure nameEq keyEq root owner (actionBeforeState (actualOccurrence (rootSite packet)))
        (suffixHead (reachedNativeHead verdict)))
      (R265PairPermit nameEq keyEq root owner (actionBeforeState (actualOccurrence (rootSite packet)))
        (suffixHead (reachedNativeHead verdict)))) -> R265AppliedGuard packet owner (reachedNativeHead verdict) seen
    applySeen (Left failure) = R265StoppedHere failure
    applySeen (Right permit) = finish permit (r265SealPermitted packet (reachedNativeHead verdict) permit)

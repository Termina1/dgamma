module DGamma.R269ActivationSweep

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5O19CartesianCursorSpike
import DGamma.R239PhysicalTail
import DGamma.R240SealedHead
import DGamma.R258RootCursor
import DGamma.R259AdvanceRoot
import DGamma.R259RootCrossing
import DGamma.R266NativeAdvance
import Decidable.Equality

import DGamma.R259LocalRootChain
import DGamma.R266FromActivation
import DGamma.R269Sweep

%default total
%unbound_implicits off

||| The literal successful O/A producer stores exactly its own seal + Done.
public export
0 r269ActivationSweep : {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} -> {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {initial, final : SystemState name key value world error} -> {source : Transitions initial final} ->
  {root : name} -> {component : Component key value world error} -> {origin, position : Nat} ->
  (old : R258RootCursor name key world error value protocol nameEq keyEq source root component origin position) ->
  {request : Action name key value world error} ->
  (head : R240SuffixHead (afterActionOccurrence (actualOccurrence (rootSite old))) request) ->
  (node : R259RootCrossing name key world error value protocol nameEq keyEq (cursorTrace (rootCursor old))
    (beforeActionOccurrence (actualOccurrence (rootSite old))) (locatedTransition (actualOccurrence (rootSite old)))
    (suffixHead head) (suffixRest head) root) ->
  R269Sweep position (S position)
    (nonEmptyToFiniteAdjacentSwapDerivation (oneExtension (r266FromActivation old head node)))
r269ActivationSweep old head node = R269SweepStep (actualOrdinal (rootSite old)) R269SweepDone

module DGamma.R269AdvanceVerdict

import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5O19CartesianCursorSpike
import DGamma.R239PhysicalTail
import DGamma.R240SealedHead
import DGamma.R258RootCursor
import DGamma.R266NativeAdvance
import DGamma.R266PairRefusal
import DGamma.R269Sweep

%default total
%unbound_implicits off

||| Refusals add no node; a successful verdict certifies the exact
||| history stored by the producer rather than any matching endpoint.
public export
0 R269AdvanceVerdict : {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} -> {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {initial, final : SystemState name key value world error} -> {source : Transitions initial final} ->
  {root, owner : name} -> {component : Component key value world error} -> {origin, position : Nat} ->
  {old : R258RootCursor name key world error value protocol nameEq keyEq source root component origin position} ->
  {request : Action name key value world error} ->
  {head : R240SuffixHead (afterActionOccurrence (actualOccurrence (rootSite old))) request} ->
  Either (R266PairRefusal nameEq keyEq root owner (actionBeforeState (actualOccurrence (rootSite old))) (suffixHead head))
    (R266NativeAdvance old head) -> Type
R269AdvanceVerdict (Left _) = Unit
R269AdvanceVerdict {position} (Right step) = R269Sweep position (S position)
  (nonEmptyToFiniteAdjacentSwapDerivation (oneExtension step))

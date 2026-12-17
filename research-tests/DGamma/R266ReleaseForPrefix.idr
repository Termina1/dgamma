module DGamma.R266ReleaseForPrefix

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5O19CartesianCursorSpike
import DGamma.CP5O19ReplayObservationSpike
import DGamma.R258RootCursor
import DGamma.R263SourceBodyCut
import DGamma.R264AttachedCut
import DGamma.R264CoreCut
import DGamma.R264FirstBundleRoot
import DGamma.R264InteriorSource
import DGamma.R264SourceFinish
import DGamma.R266BundleReleaseFor
import DGamma.R266ContinuationFor
import DGamma.R266ResidualEnd
import DGamma.R266ResidualPrefix
import DGamma.R266ResidualTerminal
import Decidable.Equality

%default total
%unbound_implicits off

||| Inspect the original first-bundle release on the literal terminal tape
||| of a strict-interior traversal, even if a local refusal ended it.
||| No release is requested from a bare or coincident-boundary result.
public export
0 R266ReleaseForPrefix : {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} -> {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {initial, final, start, end : SystemState name key value world error} -> {source : Transitions initial final} ->
  {root, owner : name} -> {component : Component key value world error} -> {origin, sourceAt, startAt : Nat} ->
  (sourcePacket : R258RootCursor name key world error value protocol nameEq keyEq source root component origin sourceAt) ->
  (old : R258RootCursor name key world error value protocol nameEq keyEq source root component origin startAt) ->
  (opening : FiniteAdjacentSwapDerivation name key world error value protocol nameEq keyEq
    (cursorTrace (rootCursor sourcePacket)) (cursorTrace (rootCursor old))) ->
  (coreStartAt : Nat) -> {word : List (Action name key value world error, RuleTag)} -> {body : Transitions start end} ->
  {cut : R263SourceBodyCut body word} -> (original : R264SourceFinish nameEq keyEq owner cut) ->
  R266ContinuationFor old original -> Type
R266ReleaseForPrefix sourcePacket old opening at (R264BareSourceFinish _) walk = Unit
R266ReleaseForPrefix sourcePacket old opening at (R264AttachedSourceFinish _ _ _ _ (R264CoincidentBoundary _ _ _) _) walk = Unit
R266ReleaseForPrefix sourcePacket old opening at (R264AttachedSourceFinish _ _ _ _ (R264StrictInterior _) firstRoot) walk =
  R266BundleReleaseFor firstRoot (o19AppendFinite opening (residualHistory (r266ResidualEnd walk))) at

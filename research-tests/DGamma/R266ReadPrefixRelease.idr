module DGamma.R266ReadPrefixRelease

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
import DGamma.R266ReadBundleRelease
import DGamma.R266ReleaseForPrefix
import DGamma.R266ResidualEnd
import DGamma.R266ResidualPrefix
import DGamma.R266ResidualTerminal
import Decidable.Equality

%default total
%unbound_implicits off

||| Follow the original first root's selected release through the opening
||| history and exactly the successful residual prefix. The old alignment
||| and new alignment are both taken from those literal cursors.
public export
0 r266ReadPrefixRelease : {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} -> {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {initial, final, start, end : SystemState name key value world error} -> {source : Transitions initial final} ->
  {root, owner : name} -> {component : Component key value world error} -> {origin, sourceAt, startAt : Nat} ->
  (sourcePacket : R258RootCursor name key world error value protocol nameEq keyEq source root component origin sourceAt) ->
  (old : R258RootCursor name key world error value protocol nameEq keyEq source root component origin startAt) ->
  (opening : FiniteAdjacentSwapDerivation name key world error value protocol nameEq keyEq
    (cursorTrace (rootCursor sourcePacket)) (cursorTrace (rootCursor old))) ->
  (front : Transitions initial start) -> {word : List (Action name key value world error, RuleTag)} ->
  {body : Transitions start end} -> (outside : Transitions end (cursorFinal (rootCursor sourcePacket))) ->
  appendTransitions front (appendTransitions body outside) = cursorTrace (rootCursor sourcePacket) ->
  {cut : R263SourceBodyCut body word} -> (original : R264SourceFinish nameEq keyEq owner cut) ->
  (walk : R266ContinuationFor old original) -> R266ReleaseForPrefix sourcePacket old opening (transitionCount front) original walk
r266ReadPrefixRelease sourcePacket old opening front outside exact (R264BareSourceFinish _) walk = ()
r266ReadPrefixRelease sourcePacket old opening front outside exact
    (R264AttachedSourceFinish _ _ _ _ (R264CoincidentBoundary _ _ _) _) walk = ()
r266ReadPrefixRelease sourcePacket old opening front outside exact
    (R264AttachedSourceFinish core bundle _ _ (R264StrictInterior _) firstRoot) walk =
  r266ReadBundleRelease (cursorTrace (rootCursor sourcePacket)) front core (appendTransitions bundle outside)
    (trans (cong (appendTransitions front) (sym (appendTransitionsAssociative core bundle outside))) exact)
    firstRoot (o19AppendFinite opening (residualHistory (r266ResidualEnd walk))) (cursorBundle (rootCursor sourcePacket))
    (cursorBundle (rootCursor (terminalRoot (r266ResidualEnd walk)))) (cursorUnique (rootCursor sourcePacket))

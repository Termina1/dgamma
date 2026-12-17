module DGamma.R271AssessmentForPrefix

import Data.List
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5O19CartesianCursorSpike
import DGamma.CP5O19ReplayObservationSpike
import DGamma.R258RootCursor
import DGamma.R262NativeWord
import DGamma.R263SourceBodyCut
import DGamma.R264AttachedCut
import DGamma.R264CoreCut
import DGamma.R264InteriorSource
import DGamma.R264SourceFinish
import DGamma.R266ContinuationFor
import DGamma.R266CrossedWidth
import DGamma.R266ResidualEnd
import DGamma.R266ResidualPrefix
import DGamma.R266ResidualTerminal
import DGamma.R267BundleCells
import DGamma.R267ImageOrdinals
import DGamma.R267MappedForPrefix
import DGamma.R267OpenFirstBundle
import DGamma.R268AfterMeasured
import DGamma.R268BeforeMeasured
import DGamma.R268CollectResidue
import DGamma.R268EdgeWord
import DGamma.R268ImageRibbon
import DGamma.R268NativeCut
import DGamma.R268ReadOwner
import DGamma.R268ReadWord
import DGamma.R268RibbonFromMapped
import DGamma.R268RibbonWord
import DGamma.R268TerminalOwner
import DGamma.R270OwnerImageRead
import DGamma.R270WindowForPrefix
import DGamma.R271AvailableWord
import DGamma.R271JoinedForcing
import DGamma.R271KeyReasons
import DGamma.R271KeysFit
import DGamma.R271KeysForPrefix

%default total
%unbound_implicits off

||| Assess only the strict attached case that has the native image join.
||| A bare or coincident case does not claim target forcing.
public export
0 R271AssessmentForPrefix : {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} -> {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {initial, final, start, end : SystemState name key value world error} -> {source : Transitions initial final} ->
  {root, owner : name} -> {component : Component key value world error} -> {origin, sourceAt, startAt : Nat} ->
  (sourcePacket : R258RootCursor name key world error value protocol nameEq keyEq source root component origin sourceAt) ->
  (old : R258RootCursor name key world error value protocol nameEq keyEq source root component origin startAt) ->
  (opening : FiniteAdjacentSwapDerivation name key world error value protocol nameEq keyEq
    (cursorTrace (rootCursor sourcePacket)) (cursorTrace (rootCursor old))) ->
  (front : Transitions initial start) -> {word : List (Action name key value world error, RuleTag)} -> {body : Transitions start end} ->
  {cut : R263SourceBodyCut body word} -> (original : R264SourceFinish nameEq keyEq owner cut) ->
  (walk : R266ContinuationFor old original) -> (cells : R267MappedForPrefix sourcePacket old opening front original walk) ->
  R270WindowForPrefix sourcePacket old opening front original walk cells ->
  R271KeysForPrefix sourcePacket old opening front original walk cells -> Type
R271AssessmentForPrefix sourcePacket old opening front (R264BareSourceFinish _) walk cells window keys = Unit
R271AssessmentForPrefix sourcePacket old opening front (R264AttachedSourceFinish _ _ _ _ (R264CoincidentBoundary _ _ _) _)
    walk cells window keys = Unit
R271AssessmentForPrefix {nameEq} {keyEq} {owner} sourcePacket old opening front
    (R264AttachedSourceFinish _ _ _ _ (R264StrictInterior _) _) walk cells window keys =
  (R271AvailableWord nameEq keyEq (readWord (imageRead window)),
   R271JoinedForcing nameEq owner (cutFront (readSplit (r268ReadOwner (r266ResidualEnd walk) (r268CollectResidue walk))))
     (cutFront (readSplit (joinedRead window)))
     (R271KeysFit (transitionCount front) (r268BeforeMeasured (rootSite (terminalRoot (r266ResidualEnd walk))))
       (r268AfterMeasured (rootSite (terminalRoot (r266ResidualEnd walk))))
       (readSplit (r268ReadOwner (r266ResidualEnd walk) (r268CollectResidue walk))) cells keys))

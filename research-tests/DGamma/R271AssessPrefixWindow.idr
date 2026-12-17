module DGamma.R271AssessPrefixWindow

import Data.List
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5O19CartesianCursorSpike
import DGamma.CP5O19ReplayObservationSpike
import DGamma.R239PhysicalTail
import DGamma.R258RootCursor
import DGamma.R262NativeWord
import DGamma.R263SourceBodyCut
import DGamma.R264AttachedCut
import DGamma.R264CoreCut
import DGamma.R264FirstBundleRoot
import DGamma.R264InteriorSource
import DGamma.R264SourceFinish
import DGamma.R266ContinuationFor
import DGamma.R266CrossedWidth
import DGamma.R266ResidualEnd
import DGamma.R266ResidualPrefix
import DGamma.R266ResidualTerminal
import DGamma.R267BirthLedger
import DGamma.R267BundleCells
import DGamma.R267BundleOrder
import DGamma.R267BundlePhases
import DGamma.R267CheckedForPrefix
import DGamma.R267ImageOrdinals
import DGamma.R267LinkReport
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
import DGamma.R271AssessmentForPrefix
import DGamma.R271AssessJoinedWindow
import DGamma.R271AvailableWord
import DGamma.R271JoinedForcing
import DGamma.R271KeyReasons
import DGamma.R271KeysFit
import DGamma.R271KeysForPrefix

%default total
%unbound_implicits off

||| Use the checked phases and bilateral links of the actual strict
||| prefix together with alignment from its literal terminal cursor.
public export
0 r271AssessPrefixWindow : {name, key, world, error : Type} -> {value : key -> Type} ->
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
  R267CheckedForPrefix sourcePacket old opening front original walk cells ->
  (window : R270WindowForPrefix sourcePacket old opening front original walk cells) ->
  (keys : R271KeysForPrefix sourcePacket old opening front original walk cells) ->
  R271AssessmentForPrefix sourcePacket old opening front original walk cells window keys
r271AssessPrefixWindow sourcePacket old opening front (R264BareSourceFinish _) walk cells checked window keys = ()
r271AssessPrefixWindow sourcePacket old opening front (R264AttachedSourceFinish _ _ _ _ (R264CoincidentBoundary _ _ _) _)
    walk cells checked window keys = ()
r271AssessPrefixWindow sourcePacket old opening front (R264AttachedSourceFinish _ _ _ _ (R264StrictInterior _) _)
    walk cells checked window keys =
  r271AssessJoinedWindow (replayAligned (cursorBundle (rootCursor (terminalRoot (r266ResidualEnd walk)))))
    cells (DPair.fst checked) (snd (DPair.snd checked)) (transitionCount front)
    (r268BeforeMeasured (rootSite (terminalRoot (r266ResidualEnd walk))))
    (r268AfterMeasured (rootSite (terminalRoot (r266ResidualEnd walk))))
    (r268ReadOwner (r266ResidualEnd walk) (r268CollectResidue walk)) window keys

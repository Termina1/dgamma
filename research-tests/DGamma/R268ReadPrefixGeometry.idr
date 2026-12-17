module DGamma.R268ReadPrefixGeometry

import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5O19CartesianCursorSpike
import DGamma.CP5O19ReplayObservationSpike
import DGamma.R258RootCursor
import DGamma.R263SourceBodyCut
import DGamma.R264AttachedCut
import DGamma.R264CoreCut
import DGamma.R264InteriorSource
import DGamma.R264SourceFinish
import DGamma.R266ContinuationFor
import DGamma.R266ResidualEnd
import DGamma.R266ResidualPrefix
import DGamma.R266ResidualTerminal
import DGamma.R267BundleCells
import DGamma.R267BundleOrder
import DGamma.R267CheckedForPrefix
import DGamma.R267ImageOrdinals
import DGamma.R267MappedForPrefix
import DGamma.R267OpenFirstBundle
import DGamma.R268CollectResidue
import DGamma.R268PrefixGeometry
import DGamma.R268ReadOwnerForRibbon
import DGamma.R268ReadRibbon
import DGamma.R268RibbonFromMapped

%default total
%unbound_implicits off

||| Take the order field from the checked R267 result itself. The owner
||| residue and the image split never select another terminal tape.
public export
0 r268ReadPrefixGeometry : {name, key, world, error : Type} -> {value : key -> Type} ->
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
  R268PrefixGeometry sourcePacket old opening front original walk cells
r268ReadPrefixGeometry sourcePacket old opening front (R264BareSourceFinish _) walk cells checked = ()
r268ReadPrefixGeometry sourcePacket old opening front (R264AttachedSourceFinish _ _ _ _ (R264CoincidentBoundary _ _ _) _) walk cells checked = ()
r268ReadPrefixGeometry sourcePacket old opening front (R264AttachedSourceFinish _ _ _ _ (R264StrictInterior _) _) walk cells checked =
  (r268ReadOwnerForRibbon (r266ResidualEnd walk) (r268CollectResidue walk) (r268RibbonFromMapped cells),
   r268ReadRibbon (cursorTrace (rootCursor (terminalRoot (r266ResidualEnd walk))))
     (r268RibbonFromMapped cells) (fst (DPair.snd checked)))

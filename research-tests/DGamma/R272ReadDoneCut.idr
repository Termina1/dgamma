module DGamma.R272ReadDoneCut

import Data.List
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5O19CartesianCursorSpike
import DGamma.CP5O19ReplayObservationSpike
import DGamma.R239PhysicalTail
import DGamma.R258RootCursor
import DGamma.R263SourceBodyCut
import DGamma.R264AttachedCut
import DGamma.R264CoreCut
import DGamma.R264FirstBundleRoot
import DGamma.R264InteriorSource
import DGamma.R264LocatedHead
import DGamma.R264RegistrationRow
import DGamma.R264SourceFinish
import DGamma.R266ContinuationFor
import DGamma.R266CrossedWidth
import DGamma.R266ResidualEnd
import DGamma.R266ResidualPrefix
import DGamma.R266ResidualTerminal
import DGamma.R267BundleCells
import DGamma.R267ImageOrdinals
import DGamma.R267MappedCell
import DGamma.R267MappedForPrefix
import DGamma.R267OpenFirstBundle
import DGamma.R268AfterMeasured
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
import DGamma.R272DoneCutFor
import DGamma.R272NoOrderedInDoneWindow
import DGamma.R272RemainingRequest

%default total
%unbound_implicits off

||| Consume exactly the source-split branch, the actual continuation
||| and the image roster at that continuation's native cut.
public export
0 r272ReadDoneCut : {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} -> {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {initial, final, start, end : SystemState name key value world error} -> {source : Transitions initial final} ->
  {root, owner : name} -> {component : Component key value world error} -> {origin, sourceAt, startAt : Nat} ->
  (sourcePacket : R258RootCursor name key world error value protocol nameEq keyEq source root component origin sourceAt) ->
  (old : R258RootCursor name key world error value protocol nameEq keyEq source root component origin startAt) ->
  (opening : FiniteAdjacentSwapDerivation name key world error value protocol nameEq keyEq
    (cursorTrace (rootCursor sourcePacket)) (cursorTrace (rootCursor old))) ->
  (front : Transitions initial start) -> {word : List (Action name key value world error, RuleTag)} ->
  {body : Transitions start end} -> {cut : R263SourceBodyCut body word} ->
  (original : R264SourceFinish nameEq keyEq owner cut) ->
  (walk : R266ContinuationFor old original) -> (cells : R267MappedForPrefix sourcePacket old opening front original walk) ->
  (window : R270WindowForPrefix sourcePacket old opening front original walk cells) ->
  R272DoneCutFor sourcePacket old opening front original walk cells window
r272ReadDoneCut sourcePacket old opening front (R264BareSourceFinish _) walk cells window = ()
r272ReadDoneCut sourcePacket old opening front (R264AttachedSourceFinish _ _ _ _ (R264CoincidentBoundary _ _ _) _) walk cells window = ()
r272ReadDoneCut sourcePacket old opening front (R264AttachedSourceFinish _ _ _ _ (R264StrictInterior _) R264NoBundleRoot)
    walk R267CellsEnd window = \_ => Left Refl
r272ReadDoneCut sourcePacket old opening front
    (R264AttachedSourceFinish _ _ _ _ (R264StrictInterior inside) (R264FirstBundleRead _ _ _ _ _ _))
    walk cells@(R267CellsBirth _ _) window = \done =>
  Right (r272NoOrderedInDoneWindow old (innerCoreCut inside) walk done
    (r268RibbonFromMapped cells) window)

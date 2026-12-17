module DGamma.R270ReadPrefixWindow

import Data.List
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5O19CartesianCursorSpike
import DGamma.CP5O19ReplayObservationSpike
import DGamma.R258RootCursor
import DGamma.R259RootRun
import DGamma.R261TargetInterval
import DGamma.R263SourceBodyCut
import DGamma.R264AttachedCut
import DGamma.R264CoreCut
import DGamma.R264InteriorSource
import DGamma.R264SourceFinish
import DGamma.R266ContinuationFor
import DGamma.R266OpeningHistory
import DGamma.R266ResidualEnd
import DGamma.R266ResidualPrefix
import DGamma.R266ResidualTerminal
import DGamma.R267BundleCells
import DGamma.R267MappedForPrefix
import DGamma.R267OpenFirstBundle
import DGamma.R268AfterMeasured
import DGamma.R268CollectResidue
import DGamma.R268ReadOwner
import DGamma.R268RibbonFromMapped
import DGamma.R269LocatedSweep
import DGamma.R269PrefixAdmission
import DGamma.R269WalkAdmission
import DGamma.R270JoinCoveredImages
import DGamma.R270StrictCoverage
import DGamma.R270WindowForPrefix

%default total
%unbound_implicits off

||| Only the strict branch requests coverage, and uses the R269 admission
||| for this walk. Its owner residue can survive a local refusal.
public export
0 r270ReadPrefixWindow : {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} -> {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {initial, final, start, end : SystemState name key value world error} -> {source : Transitions initial final} ->
  {root, owner : name} -> {component : Component key value world error} -> {origin, sourceAt, fuel : Nat} ->
  {packet : R258RootCursor name key world error value protocol nameEq keyEq source root component origin sourceAt} ->
  {run : R259RootRun fuel packet} -> {word : List (Action name key value world error, RuleTag)} ->
  (interval : R261TargetInterval ((LBegin owner, LBeginTag) :: word) run) ->
  (front : Transitions initial start) -> transitionCount front + length word = S (targetRootOrdinal interval) ->
  {body : Transitions start end} -> {cut : R263SourceBodyCut body word} ->
  (original : R264SourceFinish nameEq keyEq owner cut) ->
  (walk : R266ContinuationFor (targetRootCursor interval) original) ->
  (cells : R267MappedForPrefix packet (targetRootCursor interval) (r266OpeningHistory (targetTerminal interval)) front original walk) ->
  R269PrefixAdmission (targetRootCursor interval) original walk ->
  R270WindowForPrefix packet (targetRootCursor interval) (r266OpeningHistory (targetTerminal interval)) front original walk cells
r270ReadPrefixWindow interval front contact (R264BareSourceFinish _) walk cells _ = ()
r270ReadPrefixWindow interval front contact (R264AttachedSourceFinish _ _ _ _ (R264CoincidentBoundary _ _ _) _) walk cells _ = ()
r270ReadPrefixWindow interval front contact (R264AttachedSourceFinish _ _ _ _ (R264StrictInterior inside) first)
    walk cells admission =
  r270JoinCoveredImages (r268AfterMeasured (rootSite (terminalRoot (r266ResidualEnd walk))))
    (r268ReadOwner (r266ResidualEnd walk) (r268CollectResidue walk)) (r268RibbonFromMapped cells)
    (r270StrictCoverage front (innerCoreCut inside) contact walk (r269LocatedSweep interval walk admission) first cells)

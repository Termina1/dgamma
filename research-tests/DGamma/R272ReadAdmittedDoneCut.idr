module DGamma.R272ReadAdmittedDoneCut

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
import DGamma.R270ReadPrefixWindow
import DGamma.R270WindowForPrefix
import DGamma.R272DoneCutFor
import DGamma.R272ReadDoneCut

%default total
%unbound_implicits off

||| The window is exactly the R270 read of the R269-admitted prefix.
||| This adds neither admission nor a new forced-root selection.
public export
0 r272ReadAdmittedDoneCut : {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} -> {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {initial, final, start, end : SystemState name key value world error} -> {source : Transitions initial final} ->
  {root, owner : name} -> {component : Component key value world error} -> {origin, sourceAt, fuel : Nat} ->
  {packet : R258RootCursor name key world error value protocol nameEq keyEq source root component origin sourceAt} ->
  {run : R259RootRun fuel packet} -> {word : List (Action name key value world error, RuleTag)} ->
  (interval : R261TargetInterval ((LBegin owner, LBeginTag) :: word) run) ->
  (front : Transitions initial start) -> (contact : transitionCount front + length word = S (targetRootOrdinal interval)) ->
  {body : Transitions start end} -> {cut : R263SourceBodyCut body word} ->
  (original : R264SourceFinish nameEq keyEq owner cut) ->
  (walk : R266ContinuationFor (targetRootCursor interval) original) ->
  (cells : R267MappedForPrefix packet (targetRootCursor interval) (r266OpeningHistory (targetTerminal interval)) front original walk) ->
  (admitted : R269PrefixAdmission (targetRootCursor interval) original walk) ->
  R272DoneCutFor packet (targetRootCursor interval) (r266OpeningHistory (targetTerminal interval)) front original walk cells
    (r270ReadPrefixWindow interval front contact original walk cells admitted)
r272ReadAdmittedDoneCut {packet} interval front contact original walk cells admitted =
  r272ReadDoneCut packet (targetRootCursor interval) (r266OpeningHistory (targetTerminal interval)) front original walk cells
    (r270ReadPrefixWindow interval front contact original walk cells admitted)

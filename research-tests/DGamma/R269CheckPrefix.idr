module DGamma.R269CheckPrefix

import Data.List
import Data.Nat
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
import DGamma.R266BundleReleaseFor
import DGamma.R266ContinuationFor
import DGamma.R266OpeningHistory
import DGamma.R266ReleaseForPrefix
import DGamma.R266ResidualEnd
import DGamma.R266ResidualTerminal
import DGamma.R267BundleCells
import DGamma.R267MappedForPrefix
import DGamma.R267OpenFirstBundle
import DGamma.R269CheckStrict
import DGamma.R269LocatedSweep
import DGamma.R269PrefixAdmission
import DGamma.R269PrefixCheck
import DGamma.R269StrictCheck
import DGamma.R269Sweep
import DGamma.R269WalkAdmission

%default total
%unbound_implicits off

||| Use the literal opening history of this target interval and the
||| exact admitted R266 continuation. No alternate chain, birth, or
||| release is supplied by the consumer.
public export
0 r269CheckPrefix : {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} -> {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {initial, final, start, end : SystemState name key value world error} -> {source : Transitions initial final} ->
  {root, owner : name} -> {component : Component key value world error} -> {origin, sourceAt, fuel : Nat} ->
  {packet : R258RootCursor name key world error value protocol nameEq keyEq source root component origin sourceAt} ->
  {run : R259RootRun fuel packet} -> {word : List (Action name key value world error, RuleTag)} ->
  (interval : R261TargetInterval ((LBegin owner, LBeginTag) :: word) run) ->
  (front : Transitions initial start) -> transitionCount front + length word = S (targetRootOrdinal interval) ->
  transitionCount front = S (S sourceAt) ->
  {body : Transitions start end} -> {cut : R263SourceBodyCut body word} ->
  (original : R264SourceFinish nameEq keyEq owner cut) ->
  (walk : R266ContinuationFor (targetRootCursor interval) original) ->
  (releaseRead : R266ReleaseForPrefix packet (targetRootCursor interval) (r266OpeningHistory (targetTerminal interval))
    (transitionCount front) original walk) ->
  (cells : R267MappedForPrefix packet (targetRootCursor interval) (r266OpeningHistory (targetTerminal interval)) front original walk) ->
  R269PrefixAdmission (targetRootCursor interval) original walk ->
  R269PrefixCheck packet (targetRootCursor interval) (r266OpeningHistory (targetTerminal interval)) front original walk releaseRead cells
r269CheckPrefix interval front contact startAt (R264BareSourceFinish _) walk releaseRead cells _ = ()
r269CheckPrefix interval front contact startAt (R264AttachedSourceFinish _ _ _ _ (R264CoincidentBoundary _ _ _) _) walk releaseRead cells _ = ()
r269CheckPrefix interval front contact startAt (R264AttachedSourceFinish _ _ _ _ (R264StrictInterior inside) firstRoot)
    walk releaseRead cells admission =
  r269CheckStrict front (innerCoreCut inside) contact walk (r269LocatedSweep interval walk admission) startAt firstRoot cells releaseRead

module DGamma.R273ReadLocatedInterval

import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5O19CartesianCursorSpike
import DGamma.R258RootCursor
import DGamma.R259RootRun
import DGamma.R261TargetInterval
import DGamma.R263LocatedCore
import DGamma.R263SourceBodyCut
import DGamma.R264AttachedCut
import DGamma.R264CoreCut
import DGamma.R264InteriorSource
import DGamma.R264ReadReachedSourceFinish
import DGamma.R264SourceFinish
import DGamma.R266ContinuationFor
import DGamma.R266CrossedWidth
import DGamma.R266ResidualEnd
import DGamma.R266ResidualPrefix
import DGamma.R266ResidualTerminal
import DGamma.R268CollectResidue
import DGamma.R268NativeCut
import DGamma.R268TerminalOwner
import DGamma.R269PrefixAdmission
import DGamma.R269WalkAdmission
import DGamma.R272CoreFinish
import DGamma.R273PendingInterval
import DGamma.R273PrefixIntervalFor
import DGamma.R273ReadNonstraddlingInterval

%default total
%unbound_implicits off

||| Only the strict continuation of the actual located source Finish
||| runs the partition; it consumes admission for that very walk.
public export
0 r273ReadLocatedInterval : {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} -> {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {initial, final : SystemState name key value world error} -> {source : Transitions initial final} ->
  {root, owner : name} -> {component : Component key value world error} -> {origin, sourceAt, fuel : Nat} ->
  {packet : R258RootCursor name key world error value protocol nameEq keyEq source root component origin sourceAt} ->
  {run : R259RootRun fuel packet} -> {word : List (Action name key value world error, RuleTag)} ->
  {block : LocatedOpenEpisodeBlock name key world error value nameEq keyEq owner (cursorTrace (rootCursor packet))} ->
  (interval : R261TargetInterval ((LBegin owner, LBeginTag) :: word) run) ->
  (located : R263LocatedCore block interval) ->
  (walk : R266ContinuationFor (targetRootCursor interval) (r264ReadReachedSourceFinish nameEq keyEq located)) ->
  R269PrefixAdmission (targetRootCursor interval) (r264ReadReachedSourceFinish nameEq keyEq located) walk ->
  R273PrefixIntervalFor sourceAt (targetRootCursor interval) (r264ReadReachedSourceFinish nameEq keyEq located) walk
r273ReadLocatedInterval {name} {key} {world} {error} {value} {nameEq} {keyEq} {owner} {sourceAt} {word} interval located walk admitted =
  observe (r264ReadReachedSourceFinish nameEq keyEq located) walk admitted
  where
    0 observe : {start, end : SystemState name key value world error} -> {body : Transitions start end} ->
      {cut : R263SourceBodyCut body word} -> (original : R264SourceFinish nameEq keyEq owner cut) ->
      (actual : R266ContinuationFor (targetRootCursor interval) original) ->
      R269PrefixAdmission (targetRootCursor interval) original actual ->
      R273PrefixIntervalFor sourceAt (targetRootCursor interval) original actual
    observe (R264BareSourceFinish _) actual _ = ()
    observe (R264AttachedSourceFinish _ _ _ _ (R264CoincidentBoundary _ _ _) _) actual _ = ()
    observe (R264AttachedSourceFinish _ _ _ _ (R264StrictInterior _) _) actual admission =
      r273ReadNonstraddlingInterval interval located actual admission

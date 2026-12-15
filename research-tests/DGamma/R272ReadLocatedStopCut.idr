module DGamma.R272ReadLocatedStopCut

import Data.List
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
import DGamma.R266ResidualPrefix
import DGamma.R269PrefixAdmission
import DGamma.R269WalkAdmission
import DGamma.R272ReadStopGeometry
import DGamma.R272RemainingRequest
import DGamma.R272StopCutFor
import DGamma.R272StopGeometry

%default total
%unbound_implicits off

||| Use the original Finish identified by the actual R263 located core,
||| alongside admission for precisely the corresponding R266 walk.
public export
0 r272ReadLocatedStopCut : {name, key, world, error : Type} -> {value : key -> Type} ->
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
  R272StopCutFor sourceAt (targetRootCursor interval) (r264ReadReachedSourceFinish nameEq keyEq located) walk
r272ReadLocatedStopCut {name} {key} {world} {error} {value} {owner} {nameEq} {keyEq} {sourceAt} {word} interval located walk admitted =
  read (r264ReadReachedSourceFinish nameEq keyEq located) walk admitted
  where
    0 read : {start, end : SystemState name key value world error} -> {body : Transitions start end} ->
      {cut : R263SourceBodyCut body word} -> (original : R264SourceFinish nameEq keyEq owner cut) ->
      (walk : R266ContinuationFor (targetRootCursor interval) original) ->
      R269PrefixAdmission (targetRootCursor interval) original walk ->
      R272StopCutFor sourceAt (targetRootCursor interval) original walk
    read (R264BareSourceFinish _) actual admittedWalk = ()
    read (R264AttachedSourceFinish _ _ _ _ (R264CoincidentBoundary _ _ _) _) actual admittedWalk = ()
    read (R264AttachedSourceFinish _ _ _ _ (R264StrictInterior _) _) actual admittedWalk =
      \untried, positive => r272ReadStopGeometry interval located actual admittedWalk {untried} positive

module DGamma.R269CheckReturned

import Data.List
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5O19CartesianCursorSpike
import DGamma.R258RootCursor
import DGamma.R259RootRun
import DGamma.R259RunRoot
import DGamma.R261AdvanceStop
import DGamma.R261TargetInterval
import DGamma.R263LocatedCore
import DGamma.R264ReadReachedSourceFinish
import DGamma.R266LocatedAnalysis
import DGamma.R266OpeningHistory
import DGamma.R267LocatedCheck
import DGamma.R268LocatedGeometry
import DGamma.R268PrefixGeometry

import DGamma.R266ContinuationFor
import DGamma.R266ReleaseForPrefix
import DGamma.R267MappedForPrefix
import DGamma.R269GeometryReturn
import DGamma.R269PrefixAdmission
import DGamma.R269PrefixCheck

import DGamma.R269CheckLocated
import DGamma.R269ReturnedCheck

%default total
%unbound_implicits off

||| Read the supplied exact R268 outcome, without running a new replay.
public export
0 r269CheckReturned : {name, key, world, error : Type} -> {value : key -> Type} ->
  (protocol : RegistrationProtocol key value world error) -> (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  {initial, final : SystemState name key value world error} -> {source : Transitions initial final} ->
  (root, owner : name) -> (component : Component key value world error) -> {origin, position : Nat} ->
  (packet : R258RootCursor name key world error value protocol nameEq keyEq source root component origin position) ->
  (block : LocatedOpenEpisodeBlock name key world error value nameEq keyEq owner (cursorTrace (rootCursor packet))) ->
  (result : R269GeometryReturn protocol nameEq keyEq root owner component packet block) ->
  R269ReturnedCheck protocol nameEq keyEq root owner component packet block result
r269CheckReturned protocol nameEq keyEq root owner component packet block (Left _) = ()
r269CheckReturned protocol nameEq keyEq root owner component packet block (Right (Left _)) = ()
r269CheckReturned protocol nameEq keyEq root owner component packet block
    (Right (Right (word ** interval ** located ** analysis ** checked ** geometry))) = r269CheckLocated located analysis checked

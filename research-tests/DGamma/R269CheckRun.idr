module DGamma.R269CheckRun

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
import DGamma.R267RunLocatedBundle
import DGamma.R268LocatedGeometry
import DGamma.R268PrefixGeometry
import DGamma.R268ReadLocatedGeometry

import DGamma.R268RunLocatedGeometry
import DGamma.R269CheckReturned
import DGamma.R269GeometryReturn
import DGamma.R269ReturnedCheck

%default total
%unbound_implicits off

||| Refine the exact literal R268 outcome. No new reducer, fixture or
||| alternate trace is selected and neither refusal is turned into success.
public export
0 r269CheckRun : {name, key, world, error : Type} -> {value : key -> Type} ->
  (protocol : RegistrationProtocol key value world error) -> (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  {initial, final : SystemState name key value world error} -> {source : Transitions initial final} ->
  (root, owner : name) -> (component : Component key value world error) -> {origin, position : Nat} ->
  (packet : R258RootCursor name key world error value protocol nameEq keyEq source root component origin position) ->
  (block : LocatedOpenEpisodeBlock name key world error value nameEq keyEq owner (cursorTrace (rootCursor packet))) ->
  (0 distinct : Not (owner = root)) -> R269ReturnedCheck protocol nameEq keyEq root owner component packet block
    (r268RunLocatedGeometry protocol nameEq keyEq root owner component packet block distinct)
r269CheckRun protocol nameEq keyEq root owner component packet block distinct =
  r269CheckReturned protocol nameEq keyEq root owner component packet block
    (r268RunLocatedGeometry protocol nameEq keyEq root owner component packet block distinct)

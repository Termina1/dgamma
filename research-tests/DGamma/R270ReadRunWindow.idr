module DGamma.R270ReadRunWindow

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
import DGamma.R269GeometryReturn
import DGamma.R270ReadReturnedWindow
import DGamma.R270ReturnedWindow

%default total
%unbound_implicits off

||| Refine the exact R268 runner's result. The admitted strict branch
||| yields an owned native split and local generation-linked controls;
||| this is not admission for all runs or a new replay.
public export
0 r270ReadRunWindow : {name, key, world, error : Type} -> {value : key -> Type} ->
  (protocol : RegistrationProtocol key value world error) -> (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  {initial, final : SystemState name key value world error} -> {source : Transitions initial final} ->
  (root, owner : name) -> (component : Component key value world error) -> {origin, position : Nat} ->
  (packet : R258RootCursor name key world error value protocol nameEq keyEq source root component origin position) ->
  (block : LocatedOpenEpisodeBlock name key world error value nameEq keyEq owner (cursorTrace (rootCursor packet))) ->
  (0 distinct : Not (owner = root)) -> R270ReturnedWindow protocol nameEq keyEq root owner component packet block
    (r268RunLocatedGeometry protocol nameEq keyEq root owner component packet block distinct)
r270ReadRunWindow protocol nameEq keyEq root owner component packet block distinct =
  r270ReadReturnedWindow protocol nameEq keyEq root owner component packet block
    (r268RunLocatedGeometry protocol nameEq keyEq root owner component packet block distinct)

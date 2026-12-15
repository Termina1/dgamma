module DGamma.R270ReadReturnedWindow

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
import DGamma.R266ContinuationFor
import DGamma.R266LocatedAnalysis
import DGamma.R267LocatedCheck
import DGamma.R268LocatedGeometry
import DGamma.R269GeometryReturn
import DGamma.R269PrefixAdmission
import DGamma.R270LocatedWindow
import DGamma.R270ReadLocatedControls
import DGamma.R270ReturnedWindow

%default total
%unbound_implicits off

||| Use the observed R268 output. The old geometry inspector's verdict
||| is not a premise of the checked join and control provenance.
public export
0 r270ReadReturnedWindow : {name, key, world, error : Type} -> {value : key -> Type} ->
  (protocol : RegistrationProtocol key value world error) -> (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  {initial, final : SystemState name key value world error} -> {source : Transitions initial final} ->
  (root, owner : name) -> (component : Component key value world error) -> {origin, position : Nat} ->
  (packet : R258RootCursor name key world error value protocol nameEq keyEq source root component origin position) ->
  (block : LocatedOpenEpisodeBlock name key world error value nameEq keyEq owner (cursorTrace (rootCursor packet))) ->
  (result : R269GeometryReturn protocol nameEq keyEq root owner component packet block) ->
  R270ReturnedWindow protocol nameEq keyEq root owner component packet block result
r270ReadReturnedWindow protocol nameEq keyEq root owner component packet block (Left _) = ()
r270ReadReturnedWindow protocol nameEq keyEq root owner component packet block (Right (Left _)) = ()
r270ReadReturnedWindow protocol nameEq keyEq root owner component packet block
    (Right (Right (word ** interval ** located ** analysis ** checked ** geometry))) =
  r270ReadLocatedControls located analysis checked

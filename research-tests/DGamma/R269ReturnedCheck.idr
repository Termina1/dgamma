module DGamma.R269ReturnedCheck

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

%default total
%unbound_implicits off

||| Refusals require nothing new. A successful R268 return admits the
||| additional check just when its literal successful legs are admitted.
public export
0 R269ReturnedCheck : {name, key, world, error : Type} -> {value : key -> Type} ->
  (protocol : RegistrationProtocol key value world error) -> (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  {initial, final : SystemState name key value world error} -> {source : Transitions initial final} ->
  (root, owner : name) -> (component : Component key value world error) -> {origin, position : Nat} ->
  (packet : R258RootCursor name key world error value protocol nameEq keyEq source root component origin position) ->
  (block : LocatedOpenEpisodeBlock name key world error value nameEq keyEq owner (cursorTrace (rootCursor packet))) ->
  R269GeometryReturn protocol nameEq keyEq root owner component packet block -> Type
R269ReturnedCheck protocol nameEq keyEq root owner component packet block (Left _) = Unit
R269ReturnedCheck protocol nameEq keyEq root owner component packet block (Right (Left _)) = Unit
R269ReturnedCheck protocol nameEq keyEq root owner component packet block
    (Right (Right (word ** interval ** located ** analysis ** checked ** geometry))) =
  R269PrefixAdmission (targetRootCursor interval) (r264ReadReachedSourceFinish nameEq keyEq located) (residualWalk analysis) ->
  R269PrefixCheck packet (targetRootCursor interval) (r266OpeningHistory (targetTerminal interval)) (prefixToBlockOpening block)
    (r264ReadReachedSourceFinish nameEq keyEq located) (residualWalk analysis) (releaseReadback analysis) (mappedBundleCells checked)

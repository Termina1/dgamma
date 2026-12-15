module DGamma.R266ReadLocatedRelease

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5O19CartesianCursorSpike
import DGamma.R236ReselectionGeometry
import DGamma.R258RootCursor
import DGamma.R259RootRun
import DGamma.R261TargetInterval
import DGamma.R263LocatedCore
import DGamma.R264ReadReachedSourceFinish
import DGamma.R266ContinuationFor
import DGamma.R266OpeningHistory
import DGamma.R266ReadPrefixRelease
import DGamma.R266ReleaseForPrefix
import Data.List
import Decidable.Equality

%default total
%unbound_implicits off

||| Use the literal located block split, opening history, and residual
||| result. Neither an alternate source core nor a target row is supplied.
public export
0 r266ReadLocatedRelease : {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} -> {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {initial, final : SystemState name key value world error} -> {source : Transitions initial final} ->
  {root, owner : name} -> {component : Component key value world error} -> {origin, position, fuel : Nat} ->
  {packet : R258RootCursor name key world error value protocol nameEq keyEq source root component origin position} ->
  {run : R259RootRun fuel packet} -> {word : List (Action name key value world error, RuleTag)} ->
  {block : LocatedOpenEpisodeBlock name key world error value nameEq keyEq owner (cursorTrace (rootCursor packet))} ->
  {interval : R261TargetInterval ((LBegin owner, LBeginTag) :: word) run} ->
  (located : R263LocatedCore block interval) ->
  (walk : R266ContinuationFor (targetRootCursor interval) (r264ReadReachedSourceFinish nameEq keyEq located)) ->
  R266ReleaseForPrefix packet (targetRootCursor interval) (r266OpeningHistory (targetTerminal interval))
    (transitionCount (prefixToBlockOpening block)) (r264ReadReachedSourceFinish nameEq keyEq located) walk
r266ReadLocatedRelease {nameEq} {keyEq} {packet} {block} {interval} located walk =
  r266ReadPrefixRelease packet (targetRootCursor interval) (r266OpeningHistory (targetTerminal interval))
    (prefixToBlockOpening block) (traceAfterBlock block) (r236LocatedNativeSplit block)
    (r264ReadReachedSourceFinish nameEq keyEq located) walk

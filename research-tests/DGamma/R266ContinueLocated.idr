module DGamma.R266ContinueLocated

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5O19CartesianCursorSpike
import DGamma.R258RootCursor
import DGamma.R259RootRun
import DGamma.R261TargetInterval
import DGamma.R263LocatedCore
import DGamma.R264ReadReachedSourceFinish
import DGamma.R266ContinuationFor
import DGamma.R266ContinueSource
import DGamma.R266InitialResidualSite
import Data.List
import Decidable.Equality

%default total
%unbound_implicits off

||| Compose the observed original R264 cut with the actual R263 terminal
||| cursor. The result is indexed by the original readback, not a new block.
public export
0 r266ContinueLocated : {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} -> {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {initial, final : SystemState name key value world error} -> {source : Transitions initial final} ->
  {root, owner : name} -> {component : Component key value world error} -> {origin, position, fuel : Nat} ->
  {packet : R258RootCursor name key world error value protocol nameEq keyEq source root component origin position} ->
  {run : R259RootRun fuel packet} -> {word : List (Action name key value world error, RuleTag)} ->
  {block : LocatedOpenEpisodeBlock name key world error value nameEq keyEq owner (cursorTrace (rootCursor packet))} ->
  {interval : R261TargetInterval ((LBegin owner, LBeginTag) :: word) run} ->
  (located : R263LocatedCore block interval) ->
  R266ContinuationFor (targetRootCursor interval) (r264ReadReachedSourceFinish nameEq keyEq located)
r266ContinueLocated {nameEq} {keyEq} {block} {interval} located =
  r266ContinueSource (targetRootCursor interval) (r264ReadReachedSourceFinish nameEq keyEq located) (traceAfterBlock block)
    (r266InitialResidualSite located)

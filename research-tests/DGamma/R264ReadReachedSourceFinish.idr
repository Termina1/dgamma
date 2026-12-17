module DGamma.R264ReadReachedSourceFinish

import DGamma.Calculus
import DGamma.CP3
import DGamma.Metatheory
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5O19CartesianCursorSpike
import DGamma.R258RootCursor
import DGamma.R259RootRun
import DGamma.R261TargetInterval
import DGamma.R263LocatedCore
import DGamma.R264LocatedBodyAlignment
import DGamma.R264ReadSourceFinish
import DGamma.R264SourceFinish
import Decidable.Equality

%default total
%unbound_implicits off

||| Read back just the source side of the actual R263 result. In
||| particular the native grammar and alignment come from the supplied
||| reached source block and its cursor, never from the target word.
public export
0 r264ReadReachedSourceFinish : {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} -> (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  {initial, final : SystemState name key value world error} -> {source : Transitions initial final} ->
  {root, owner : name} -> {component : Component key value world error} -> {origin, position, fuel : Nat} ->
  {packet : R258RootCursor name key world error value protocol nameEq keyEq source root component origin position} ->
  {run : R259RootRun fuel packet} -> {word : List (Action name key value world error, RuleTag)} ->
  {block : LocatedOpenEpisodeBlock name key world error value nameEq keyEq owner (cursorTrace (rootCursor packet))} ->
  {interval : R261TargetInterval ((LBegin owner, LBeginTag) :: word) run} ->
  (located : R263LocatedCore block interval) -> R264SourceFinish nameEq keyEq owner (sourceCut located)
r264ReadReachedSourceFinish nameEq keyEq {owner} {packet} {block} located =
  r264ReadSourceFinish nameEq keyEq owner (blockActorOnly block)
    (r264LocatedBodyAlignment block (replayAligned (cursorBundle (rootCursor packet))))
    (sourceLeading located) (sourceCut located)

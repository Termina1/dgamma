module DGamma.R265LocatedSourceHead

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
import DGamma.R264SourceFinish
import DGamma.R265SourceFinishHead
import DGamma.R265SourceNeighbor
import Data.List
import Decidable.Equality

%default total
%unbound_implicits off

||| Take the first role from an observed R264 source result on the actual
||| R263 output. Alignment comes from that result's starting cursor.
public export
0 r265LocatedSourceHead : {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} -> {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {initial, final : SystemState name key value world error} -> {source : Transitions initial final} ->
  {root, owner : name} -> {component : Component key value world error} -> {origin, position, fuel : Nat} ->
  {packet : R258RootCursor name key world error value protocol nameEq keyEq source root component origin position} ->
  {run : R259RootRun fuel packet} -> {word : List (Action name key value world error, RuleTag)} ->
  {block : LocatedOpenEpisodeBlock name key world error value nameEq keyEq owner (cursorTrace (rootCursor packet))} ->
  {interval : R261TargetInterval ((LBegin owner, LBeginTag) :: word) run} ->
  (located : R263LocatedCore block interval) -> R264SourceFinish nameEq keyEq owner (sourceCut located) ->
  Maybe (R265SourceNeighbor nameEq keyEq owner (sourceCut located) (traceAfterBlock block))
r265LocatedSourceHead {packet} {block} located observed =
  r265SourceFinishHead observed (sourceLeading located) (sourceFromPrefix located)
    (r264LocatedBodyAlignment block (replayAligned (cursorBundle (rootCursor packet)))) (traceAfterBlock block)

module DGamma.R267MapLocatedBundle

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5O19CartesianCursorSpike
import DGamma.R236ReselectionGeometry
import DGamma.R258RootCursor
import DGamma.R259RootRun
import DGamma.R261TargetInterval
import DGamma.R263LocatedCore
import DGamma.R264ReadReachedSourceFinish
import DGamma.R266LocatedAnalysis
import DGamma.R266OpeningHistory
import DGamma.R267MappedForPrefix
import DGamma.R267MapPrefixBundle
import Data.List
import Decidable.Equality

%default total
%unbound_implicits off

||| Run the bundle walk on the exact R266 result already in hand. Neither
||| the successful history nor the original located block is rerun/chosen.
public export
0 r267MapLocatedBundle : {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} -> {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {initial, final : SystemState name key value world error} -> {source : Transitions initial final} ->
  {root, owner : name} -> {component : Component key value world error} -> {origin, position, fuel : Nat} ->
  {packet : R258RootCursor name key world error value protocol nameEq keyEq source root component origin position} ->
  {run : R259RootRun fuel packet} -> {word : List (Action name key value world error, RuleTag)} ->
  {block : LocatedOpenEpisodeBlock name key world error value nameEq keyEq owner (cursorTrace (rootCursor packet))} ->
  {interval : R261TargetInterval ((LBegin owner, LBeginTag) :: word) run} ->
  (located : R263LocatedCore block interval) -> (analysis : R266LocatedAnalysis located) ->
  R267MappedForPrefix packet (targetRootCursor interval) (r266OpeningHistory (targetTerminal interval))
    (prefixToBlockOpening block) (r264ReadReachedSourceFinish nameEq keyEq located) (residualWalk analysis)
r267MapLocatedBundle {nameEq} {keyEq} {packet} {block} {interval} located analysis =
  r267MapPrefixBundle packet (targetRootCursor interval) (r266OpeningHistory (targetTerminal interval))
    (prefixToBlockOpening block) (traceAfterBlock block) (r236LocatedNativeSplit block)
    (r264ReadReachedSourceFinish nameEq keyEq located) (residualWalk analysis)

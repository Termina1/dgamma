module DGamma.R268ReadLocatedGeometry

import Data.List
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5O19CartesianCursorSpike
import DGamma.R258RootCursor
import DGamma.R259RootRun
import DGamma.R261TargetInterval
import DGamma.R263LocatedCore
import DGamma.R264ReadReachedSourceFinish
import DGamma.R266LocatedAnalysis
import DGamma.R266OpeningHistory
import DGamma.R267LocatedCheck
import DGamma.R268LocatedGeometry
import DGamma.R268ReadPrefixGeometry

%default total
%unbound_implicits off

||| Supplement the exact native result and its checked mapped ordinal
||| report. No other owner, cursor or tape is accepted as input.
public export
0 r268ReadLocatedGeometry : {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} -> {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {initial, final : SystemState name key value world error} -> {source : Transitions initial final} ->
  {root, owner : name} -> {component : Component key value world error} -> {origin, position, fuel : Nat} ->
  {packet : R258RootCursor name key world error value protocol nameEq keyEq source root component origin position} ->
  {run : R259RootRun fuel packet} -> {word : List (Action name key value world error, RuleTag)} ->
  {block : LocatedOpenEpisodeBlock name key world error value nameEq keyEq owner (cursorTrace (rootCursor packet))} ->
  {interval : R261TargetInterval ((LBegin owner, LBeginTag) :: word) run} ->
  (located : R263LocatedCore block interval) -> (analysis : R266LocatedAnalysis located) ->
  (checked : R267LocatedCheck analysis) -> R268LocatedGeometry located analysis checked
r268ReadLocatedGeometry {nameEq} {keyEq} {packet} {block} {interval} located analysis checked =
  r268ReadPrefixGeometry packet (targetRootCursor interval) (r266OpeningHistory (targetTerminal interval))
    (prefixToBlockOpening block) (r264ReadReachedSourceFinish nameEq keyEq located) (residualWalk analysis)
    (mappedBundleCells checked) (checkedBundleCells checked)

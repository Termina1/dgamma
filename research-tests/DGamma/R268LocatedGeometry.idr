module DGamma.R268LocatedGeometry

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
import DGamma.R268PrefixGeometry

%default total
%unbound_implicits off

||| Additional geometry on an already checked located result, leaving all
||| of R266's release and R267's phase/generation fields intact.
public export
0 R268LocatedGeometry : {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} -> {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {initial, final : SystemState name key value world error} -> {source : Transitions initial final} ->
  {root, owner : name} -> {component : Component key value world error} -> {origin, position, fuel : Nat} ->
  {packet : R258RootCursor name key world error value protocol nameEq keyEq source root component origin position} ->
  {run : R259RootRun fuel packet} -> {word : List (Action name key value world error, RuleTag)} ->
  {block : LocatedOpenEpisodeBlock name key world error value nameEq keyEq owner (cursorTrace (rootCursor packet))} ->
  {interval : R261TargetInterval ((LBegin owner, LBeginTag) :: word) run} ->
  (located : R263LocatedCore block interval) -> (analysis : R266LocatedAnalysis located) -> R267LocatedCheck analysis -> Type
R268LocatedGeometry {nameEq} {keyEq} {packet} {block} {interval} located analysis checked =
  R268PrefixGeometry packet (targetRootCursor interval) (r266OpeningHistory (targetTerminal interval))
    (prefixToBlockOpening block) (r264ReadReachedSourceFinish nameEq keyEq located) (residualWalk analysis) (mappedBundleCells checked)

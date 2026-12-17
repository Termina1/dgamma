module DGamma.R267CheckLocatedBundle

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
import DGamma.R267CheckPrefix
import DGamma.R267CheckedForPrefix
import DGamma.R267LocatedCheck
import DGamma.R267MapLocatedBundle
import DGamma.R267MappedForPrefix
import Data.List
import Decidable.Equality

%default total
%unbound_implicits off

||| Compose transport and inspection on the supplied R266 history. For
||| caller-constructed results this follows the stored derivation as is;
||| it does not assert one-node provenance for each stored extension.
public export
0 r267CheckLocatedBundle : {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} -> {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {initial, final : SystemState name key value world error} -> {source : Transitions initial final} ->
  {root, owner : name} -> {component : Component key value world error} -> {origin, position, fuel : Nat} ->
  {packet : R258RootCursor name key world error value protocol nameEq keyEq source root component origin position} ->
  {run : R259RootRun fuel packet} -> {word : List (Action name key value world error, RuleTag)} ->
  {block : LocatedOpenEpisodeBlock name key world error value nameEq keyEq owner (cursorTrace (rootCursor packet))} ->
  {interval : R261TargetInterval ((LBegin owner, LBeginTag) :: word) run} ->
  (located : R263LocatedCore block interval) -> (analysis : R266LocatedAnalysis located) -> R267LocatedCheck analysis
r267CheckLocatedBundle {nameEq} {keyEq} {packet} {block} {interval} located analysis =
  inspect (r267MapLocatedBundle located analysis)
  where
    0 inspect : R267MappedForPrefix packet (targetRootCursor interval) (r266OpeningHistory (targetTerminal interval))
      (prefixToBlockOpening block) (r264ReadReachedSourceFinish nameEq keyEq located) (residualWalk analysis) -> R267LocatedCheck analysis
    inspect mapped = MkR267LocatedCheck {analysis} mapped
      (r267CheckPrefix packet (targetRootCursor interval) (r266OpeningHistory (targetTerminal interval))
        (prefixToBlockOpening block) (r264ReadReachedSourceFinish nameEq keyEq located) (residualWalk analysis) mapped)

module DGamma.R266AnalyzeLocated

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5O19CartesianCursorSpike
import DGamma.R258RootCursor
import DGamma.R259RootRun
import DGamma.R261TargetInterval
import DGamma.R263LocatedCore
import DGamma.R264ReadReachedSourceFinish
import DGamma.R266ContinuationFor
import DGamma.R266ContinueLocated
import DGamma.R266LocatedAnalysis
import DGamma.R266OpeningHistory
import DGamma.R266ReadLocatedRelease
import DGamma.R266ReleaseForPrefix
import Decidable.Equality

%default total
%unbound_implicits off

||| Run the mixed residual walk and read the first original release on
||| the very endpoint of that result, with no second trace selection.
public export
0 r266AnalyzeLocated : {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} -> {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {initial, final : SystemState name key value world error} -> {source : Transitions initial final} ->
  {root, owner : name} -> {component : Component key value world error} -> {origin, position, fuel : Nat} ->
  {packet : R258RootCursor name key world error value protocol nameEq keyEq source root component origin position} ->
  {run : R259RootRun fuel packet} -> {word : List (Action name key value world error, RuleTag)} ->
  {block : LocatedOpenEpisodeBlock name key world error value nameEq keyEq owner (cursorTrace (rootCursor packet))} ->
  {interval : R261TargetInterval ((LBegin owner, LBeginTag) :: word) run} ->
  (located : R263LocatedCore block interval) -> R266LocatedAnalysis located
r266AnalyzeLocated {nameEq} {keyEq} {interval} located = certify (r266ContinueLocated located)
  where
    0 certify : (walk : R266ContinuationFor (targetRootCursor interval) (r264ReadReachedSourceFinish nameEq keyEq located)) ->
      R266LocatedAnalysis located
    certify walk = MkR266LocatedAnalysis walk (r266ReadLocatedRelease located walk)

module DGamma.R265ContinueLocated

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5O19CartesianCursorSpike
import DGamma.R258RootCursor
import DGamma.R259RootRun
import DGamma.R261TargetInterval
import DGamma.R263LocatedCore
import DGamma.R264ReadReachedSourceFinish
import DGamma.R264SourceFinish
import DGamma.R265ApplyVerdict
import DGamma.R265JudgeLocatedNeighbor
import DGamma.R265LocatedExtension
import DGamma.R265LocatedSourceHead
import DGamma.R265ReachedVerdict
import DGamma.R265SourceNeighbor
import Data.List
import Decidable.Equality

%default total
%unbound_implicits off

||| Keep the original R264 source result (including its original bundle)
||| unchanged and separate. Only its strict-interior case calls the
||| next-pair extension; no source release justifies target attachment.
public export
0 r265ContinueLocated : {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} -> {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {initial, final : SystemState name key value world error} -> {source : Transitions initial final} ->
  {root, owner : name} -> {component : Component key value world error} -> {origin, position, fuel : Nat} ->
  {packet : R258RootCursor name key world error value protocol nameEq keyEq source root component origin position} ->
  {run : R259RootRun fuel packet} -> {word : List (Action name key value world error, RuleTag)} ->
  {block : LocatedOpenEpisodeBlock name key world error value nameEq keyEq owner (cursorTrace (rootCursor packet))} ->
  {interval : R261TargetInterval ((LBegin owner, LBeginTag) :: word) run} ->
  (located : R263LocatedCore block interval) ->
  (original : R264SourceFinish nameEq keyEq owner (sourceCut located) **
    (original = r264ReadReachedSourceFinish nameEq keyEq located, Maybe (R265LocatedExtension located)))
r265ContinueLocated {nameEq} {keyEq} {owner} {block} {interval} located =
  observeOriginal (r264ReadReachedSourceFinish nameEq keyEq located) Refl
  where
    0 finish : (neighbor : R265SourceNeighbor nameEq keyEq owner (sourceCut located) (traceAfterBlock block)) ->
      R265ReachedVerdict (targetRootCursor interval) owner
        (transitionAction (sourceNeighborEdge neighbor)) (transitionTag (sourceNeighborEdge neighbor)) -> R265LocatedExtension located
    finish neighbor verdict = MkR265LocatedExtension neighbor verdict (r265ApplyVerdict (targetRootCursor interval) verdict)

    0 observeOriginal : (original : R264SourceFinish nameEq keyEq owner (sourceCut located)) ->
      original = r264ReadReachedSourceFinish nameEq keyEq located ->
      (seen : R264SourceFinish nameEq keyEq owner (sourceCut located) **
        (seen = r264ReadReachedSourceFinish nameEq keyEq located, Maybe (R265LocatedExtension located)))
    observeOriginal original exact = case r265LocatedSourceHead located original of
      Nothing => (original ** (exact, Nothing))
      Just neighbor => (original ** (exact, Just (finish neighbor (r265JudgeLocatedNeighbor located neighbor))))

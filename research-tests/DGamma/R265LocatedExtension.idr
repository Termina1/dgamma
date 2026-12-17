module DGamma.R265LocatedExtension

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5O19CartesianCursorSpike
import DGamma.R258RootCursor
import DGamma.R259RootRun
import DGamma.R261TargetInterval
import DGamma.R263LocatedCore
import DGamma.R265AppliedGuard
import DGamma.R265ReachedVerdict
import DGamma.R265SourceNeighbor
import Data.List
import Decidable.Equality

%default total
%unbound_implicits off

||| One reached continuation outcome; the source neighbor labels index
||| the real reached verdict, whose exact result indexes the next step.
public export
record R265LocatedExtension
  {name, key, world, error : Type} {value : key -> Type}
  {protocol : RegistrationProtocol key value world error} {nameEq : DecEq name} {keyEq : DecEq key}
  {initial, final : SystemState name key value world error} {source : Transitions initial final}
  {root, owner : name} {component : Component key value world error} {origin, position, fuel : Nat}
  {packet : R258RootCursor name key world error value protocol nameEq keyEq source root component origin position}
  {run : R259RootRun fuel packet} {word : List (Action name key value world error, RuleTag)}
  {block : LocatedOpenEpisodeBlock name key world error value nameEq keyEq owner (cursorTrace (rootCursor packet))}
  {interval : R261TargetInterval ((LBegin owner, LBeginTag) :: word) run}
  (located : R263LocatedCore block interval) where
  constructor MkR265LocatedExtension
  extensionSourceHead : R265SourceNeighbor nameEq keyEq owner (sourceCut located) (traceAfterBlock block)
  extensionVerdict : R265ReachedVerdict (targetRootCursor interval) owner
    (transitionAction (sourceNeighborEdge extensionSourceHead)) (transitionTag (sourceNeighborEdge extensionSourceHead))
  0 extensionResult : R265AppliedGuard (targetRootCursor interval) owner
    (reachedNativeHead extensionVerdict) (pairGuardVerdict extensionVerdict)

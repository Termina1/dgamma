module DGamma.R264RestrictFromSourceClear

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5O19CartesianCursorSpike
import DGamma.R258RootCursor
import DGamma.R259RootRun
import DGamma.R261TargetInterval
import DGamma.R262BuildRestrictedBlock
import DGamma.R262OpenedCore
import DGamma.R262RestrictedObstruction
import DGamma.R262TargetCut
import DGamma.R263ClearTargetAfter
import DGamma.R263LocatedCore
import DGamma.R263PositiveAtCut
import DGamma.R263R262Positive
import DGamma.R263SourceBodyCut
import DGamma.R263TerminalSupport
import Decidable.Equality

%default total
%unbound_implicits off

||| Supply genuine source clearance to the existing R263 target proof.
||| The result remains the restricted R262 block, not target attachment.
public export
0 r264RestrictFromSourceClear : {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} -> (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  {initial, final : SystemState name key value world error} -> {source : Transitions initial final} ->
  {root, owner : name} -> {component : Component key value world error} -> {origin, position, fuel : Nat} ->
  {packet : R258RootCursor name key world error value protocol nameEq keyEq source root component origin position} ->
  {run : R259RootRun fuel packet} -> {word : List (Action name key value world error, RuleTag)} ->
  {block : LocatedOpenEpisodeBlock name key world error value nameEq keyEq owner (cursorTrace (rootCursor packet))} ->
  {interval : R261TargetInterval ((LBegin owner, LBeginTag) :: word) run} ->
  (located : R263LocatedCore block interval) -> NoLifecycleBy owner (sourceResidue (sourceCut located)) ->
  (positive : R263PositiveAtCut nameEq keyEq owner (reachedCut located) **
    r262BuildRestrictedBlock nameEq keyEq owner (reachedCut located) (reachedOpening located) = Right positive)
r264RestrictFromSourceClear nameEq keyEq {owner} {block} {interval} located clear =
  r263R262Positive nameEq keyEq owner (reachedCut located) (reachedOpening located) (reachedPrefixClear located)
    (r263ClearTargetAfter nameEq located clear) (r263TerminalSupport nameEq (targetTerminal interval) block)

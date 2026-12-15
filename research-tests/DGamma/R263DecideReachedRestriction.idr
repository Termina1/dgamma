module DGamma.R263DecideReachedRestriction

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5O19CartesianCursorSpike
import DGamma.R258RootCursor
import DGamma.R259RootRun
import DGamma.R261TargetInterval
import DGamma.R262BuildRestrictedBlock
import DGamma.R262ExteriorViolation
import DGamma.R262OpenedCore
import DGamma.R262RestrictedObstruction
import DGamma.R262TargetCut
import DGamma.R263DecideResidueClear
import DGamma.R263LocatedCore
import DGamma.R263PositiveAtCut
import DGamma.R263R262Positive
import DGamma.R263SourceBodyCut
import DGamma.R263TerminalSupport
import Decidable.Equality

%default total
%unbound_implicits off

||| Once the run reaches its checked activation, residue clearance is
||| the only check this producer needs. Prefix clearance and final support
||| are proved, and a clear residue proves the literal R262 Right branch.
public export
0 r263DecideReachedRestriction : {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} -> (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  {initial, final : SystemState name key value world error} -> {source : Transitions initial final} ->
  {root, owner : name} -> {component : Component key value world error} -> {origin, position, fuel : Nat} ->
  {packet : R258RootCursor name key world error value protocol nameEq keyEq source root component origin position} ->
  {run : R259RootRun fuel packet} -> {word : List (Action name key value world error, RuleTag)} ->
  {block : LocatedOpenEpisodeBlock name key world error value nameEq keyEq owner (cursorTrace (rootCursor packet))} ->
  {interval : R261TargetInterval ((LBegin owner, LBeginTag) :: word) run} ->
  (core : R263LocatedCore block interval) -> Either (R262ExteriorViolation owner (sourceResidue (sourceCut core)))
    (NoLifecycleBy owner (sourceResidue (sourceCut core)),
     (positive : R263PositiveAtCut nameEq keyEq owner (reachedCut core) **
      r262BuildRestrictedBlock nameEq keyEq owner (reachedCut core) (reachedOpening core) = Right positive))
r263DecideReachedRestriction nameEq keyEq {owner} {block} {interval} core =
  case r263DecideResidueClear nameEq core of
    Left hit => Left hit
    Right (residueClear, suffixClear) => Right (residueClear,
      r263R262Positive nameEq keyEq owner (reachedCut core) (reachedOpening core) (reachedPrefixClear core) suffixClear
        (r263TerminalSupport nameEq (targetTerminal interval) block))

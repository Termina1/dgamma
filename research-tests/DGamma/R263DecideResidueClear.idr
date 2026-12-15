module DGamma.R263DecideResidueClear

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5O19CartesianCursorSpike
import DGamma.R258RootCursor
import DGamma.R259RootRun
import DGamma.R261TargetInterval
import DGamma.R262ExteriorViolation
import DGamma.R262InspectExterior
import DGamma.R262TargetCut
import DGamma.R263ClearTargetAfter
import DGamma.R263LocatedCore
import DGamma.R263SourceBodyCut
import Decidable.Equality

%default total
%unbound_implicits off

||| Inspect exactly the source body cells left after Finish. A negative
||| result is a native residue hit, never an out-of-range mapping failure.
public export
0 r263DecideResidueClear : {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} -> (nameEq : DecEq name) -> {keyEq : DecEq key} ->
  {initial, final : SystemState name key value world error} -> {source : Transitions initial final} ->
  {root, owner : name} -> {component : Component key value world error} -> {origin, position, fuel : Nat} ->
  {packet : R258RootCursor name key world error value protocol nameEq keyEq source root component origin position} ->
  {run : R259RootRun fuel packet} -> {word : List (Action name key value world error, RuleTag)} ->
  {block : LocatedOpenEpisodeBlock name key world error value nameEq keyEq owner (cursorTrace (rootCursor packet))} ->
  {interval : R261TargetInterval ((LBegin owner, LBeginTag) :: word) run} ->
  (core : R263LocatedCore block interval) -> Either (R262ExteriorViolation owner (sourceResidue (sourceCut core)))
    (NoLifecycleBy owner (sourceResidue (sourceCut core)),
     NoLifecycleBy owner (MoreTransitions (targetRootEdge (reachedCut core)) (targetAfterRoot (reachedCut core))))
r263DecideResidueClear nameEq {owner} core =
  case r262InspectExterior nameEq owner (sourceResidue (sourceCut core)) of
    Left hit => Left hit
    Right clear => Right (clear, r263ClearTargetAfter nameEq core clear)

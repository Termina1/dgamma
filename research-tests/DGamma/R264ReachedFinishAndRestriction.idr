module DGamma.R264ReachedFinishAndRestriction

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
import DGamma.R263LocatedCore
import DGamma.R263PositiveAtCut
import DGamma.R263SourceBodyCut
import DGamma.R264DecideSourceClear
import DGamma.R264ReadReachedSourceFinish
import DGamma.R264RestrictFromSourceClear
import DGamma.R264SourceFinish
import Decidable.Equality

%default total
%unbound_implicits off

||| Return the source readback separately from the restricted target
||| decision. A native source hit is not a target attachment verdict.
public export
0 r264ReachedFinishAndRestriction : {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} -> (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  {initial, final : SystemState name key value world error} -> {source : Transitions initial final} ->
  {root, owner : name} -> {component : Component key value world error} -> {origin, position, fuel : Nat} ->
  {packet : R258RootCursor name key world error value protocol nameEq keyEq source root component origin position} ->
  {run : R259RootRun fuel packet} -> {word : List (Action name key value world error, RuleTag)} ->
  {block : LocatedOpenEpisodeBlock name key world error value nameEq keyEq owner (cursorTrace (rootCursor packet))} ->
  {interval : R261TargetInterval ((LBegin owner, LBeginTag) :: word) run} ->
  (located : R263LocatedCore block interval) ->
  (R264SourceFinish nameEq keyEq owner (sourceCut located),
    Either (R262ExteriorViolation owner (sourceResidue (sourceCut located)))
      (NoLifecycleBy owner (sourceResidue (sourceCut located)),
        (positive : R263PositiveAtCut nameEq keyEq owner (reachedCut located) **
          r262BuildRestrictedBlock nameEq keyEq owner (reachedCut located) (reachedOpening located) = Right positive)))
r264ReachedFinishAndRestriction nameEq keyEq {owner} located =
  read (r264ReadReachedSourceFinish nameEq keyEq located)
  where
    0 read : R264SourceFinish nameEq keyEq owner (sourceCut located) ->
      (R264SourceFinish nameEq keyEq owner (sourceCut located),
        Either (R262ExteriorViolation owner (sourceResidue (sourceCut located)))
          (NoLifecycleBy owner (sourceResidue (sourceCut located)),
            (positive : R263PositiveAtCut nameEq keyEq owner (reachedCut located) **
              r262BuildRestrictedBlock nameEq keyEq owner (reachedCut located) (reachedOpening located) = Right positive)))
    read observed = case r264DecideSourceClear nameEq owner observed of
      Left hit => (observed, Left hit)
      Right clear => (observed, Right (clear, r264RestrictFromSourceClear nameEq keyEq located clear))

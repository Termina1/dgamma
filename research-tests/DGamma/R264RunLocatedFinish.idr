module DGamma.R264RunLocatedFinish

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5O19CartesianCursorSpike
import DGamma.R258RootCursor
import DGamma.R259RootRun
import DGamma.R259RunRoot
import DGamma.R261AdvanceStop
import DGamma.R261TargetInterval
import DGamma.R262BuildRestrictedBlock
import DGamma.R262ExteriorViolation
import DGamma.R262OpenedCore
import DGamma.R262RestrictedObstruction
import DGamma.R262TargetCut
import DGamma.R263LocatedCore
import DGamma.R263PositiveAtCut
import DGamma.R263RunLocatedCore
import DGamma.R263SourceBodyCut
import DGamma.R264ReachedFinishAndRestriction
import DGamma.R264SourceFinish
import Data.List
import Decidable.Equality

%default total
%unbound_implicits off

||| Inspect the literal R263 run without changing either early outcome.
||| On success keep the source geometry separately from the result of
||| applying R263's restricted target proof to genuine residue clearance.
public export
0 r264RunLocatedFinish : {name, key, world, error : Type} -> {value : key -> Type} ->
  (protocol : RegistrationProtocol key value world error) -> (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  {initial, final : SystemState name key value world error} -> {source : Transitions initial final} ->
  (root, owner : name) -> (component : Component key value world error) -> {origin, position : Nat} ->
  (packet : R258RootCursor name key world error value protocol nameEq keyEq source root component origin position) ->
  (block : LocatedOpenEpisodeBlock name key world error value nameEq keyEq owner (cursorTrace (rootCursor packet))) ->
  Not (owner = root) -> Either (Not (transitionCount (traceBeforeBlock block) = S position))
    (Either (R261AdvanceStop owner (blockBody block))
      (word : List (Action name key value world error, RuleTag) **
        interval : R261TargetInterval ((LBegin owner, LBeginTag) :: word)
          (r259RunRoot protocol nameEq keyEq root component (S (length word)) packet) **
        located : R263LocatedCore block interval **
        (R264SourceFinish nameEq keyEq owner (sourceCut located),
          Either (R262ExteriorViolation owner (sourceResidue (sourceCut located)))
            (NoLifecycleBy owner (sourceResidue (sourceCut located)),
              (positive : R263PositiveAtCut nameEq keyEq owner (reachedCut located) **
                r262BuildRestrictedBlock nameEq keyEq owner (reachedCut located) (reachedOpening located) = Right positive)))))
r264RunLocatedFinish protocol nameEq keyEq root owner component packet block distinct =
  case r263RunLocatedCore protocol nameEq keyEq root owner component packet block distinct of
    Left apart => Left apart
    Right (Left stopped) => Right (Left stopped)
    Right (Right (word ** interval ** located)) =>
      Right (Right (word ** interval ** located ** r264ReachedFinishAndRestriction nameEq keyEq located))

module DGamma.R263LocatedRestrictedBlock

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
import DGamma.R263DecideReachedRestriction
import DGamma.R263LocatedCore
import DGamma.R263PositiveAtCut
import DGamma.R263RunLocatedCore
import DGamma.R263SourceBodyCut
import Data.List
import Decidable.Equality

%default total
%unbound_implicits off

||| On a supplied reached located source block, retain non-contact and
||| first interruption. On the exact interpreter return, retain a first
||| source residue hit or the literal R262 Right branch at these cuts.
public export
0 r263LocatedRestrictedBlock : {name, key, world, error : Type} -> {value : key -> Type} ->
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
        core : R263LocatedCore block interval **
        Either (R262ExteriorViolation owner (sourceResidue (sourceCut core)))
          (NoLifecycleBy owner (sourceResidue (sourceCut core)),
           (positive : R263PositiveAtCut nameEq keyEq owner (reachedCut core) **
             r262BuildRestrictedBlock nameEq keyEq owner (reachedCut core) (reachedOpening core) = Right positive))))
r263LocatedRestrictedBlock protocol nameEq keyEq root owner component packet block distinct =
  case r263RunLocatedCore protocol nameEq keyEq root owner component packet block distinct of
    Left apart => Left apart
    Right (Left stopped) => Right (Left stopped)
    Right (Right (word ** interval ** core)) =>
      Right (Right (word ** interval ** core ** r263DecideReachedRestriction nameEq keyEq core))

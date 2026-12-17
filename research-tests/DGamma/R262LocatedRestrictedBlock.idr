module DGamma.R262LocatedRestrictedBlock

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5O19CartesianCursorSpike
import DGamma.R258RootCursor
import DGamma.R259PhysicalWord
import DGamma.R259RootRun
import DGamma.R259RunRoot
import DGamma.R261AdvanceStop
import DGamma.R261LocatedTargetInterval
import DGamma.R261TargetInterval
import DGamma.R262ReachRestrictedBlock
import DGamma.R262ReachedRestriction
import Data.List
import Decidable.Equality

%default total
%unbound_implicits off

||| From a supplied located source block, preserve R261's exact contact
||| and interruption verdicts. In the successful interpreter branch,
||| return the cut, checked installed core and exact-cut restriction
||| verdict on the run's actual terminal cursor.
public export
0 r262LocatedRestrictedBlock : {name, key, world, error : Type} -> {value : key -> Type} ->
  (protocol : RegistrationProtocol key value world error) -> (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  {initial, final : SystemState name key value world error} -> {source : Transitions initial final} ->
  (root, owner : name) -> (component : Component key value world error) -> {origin, position : Nat} ->
  (packet : R258RootCursor name key world error value protocol nameEq keyEq source root component origin position) ->
  (block : LocatedOpenEpisodeBlock name key world error value nameEq keyEq owner (cursorTrace (rootCursor packet))) ->
  Not (owner = root) -> Either (Not (transitionCount (traceBeforeBlock block) = S position))
    (transitionCount (traceBeforeBlock block) = S position,
      Either (R261AdvanceStop owner (blockBody block))
        (word : List (Action name key value world error, RuleTag) **
          (interval : R261TargetInterval ((LBegin owner, LBeginTag) :: word)
               (r259RunRoot protocol nameEq keyEq root component (S (length word)) packet) **
            (R259PhysicalWord (cursorTrace (rootCursor packet)) (S position) ((LBegin owner, LBeginTag) :: word),
             R262ReachedRestriction owner interval))))
r262LocatedRestrictedBlock protocol nameEq keyEq root owner component packet block distinct =
  case r261LocatedTargetInterval protocol nameEq keyEq root owner component packet block distinct of
    Left apart => Left apart
    Right (contact, Left stopped) => Right (contact, Left stopped)
    Right (contact, Right (word ** (grammar, sourceSites, interval))) =>
      Right (contact, Right (word ** (interval ** (sourceSites, r262ReachRestrictedBlock nameEq keyEq interval grammar))))

module DGamma.R263RunLocatedCore

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5O19CartesianCursorSpike
import DGamma.R258RootCursor
import DGamma.R259RootRun
import DGamma.R259RunRoot
import DGamma.R261AdvancePrefix
import DGamma.R261AdvanceStop
import DGamma.R261InspectLocatedOpening
import DGamma.R261MeasureRunTarget
import DGamma.R261RunLocatedPrefix
import DGamma.R261TargetInterval
import DGamma.R263LocatedCore
import DGamma.R263ReadLocatedCore
import Data.List
import Decidable.Equality

%default total
%unbound_implicits off

||| Use the literal erased R261 scan and R259 interpreter. Retain the
||| observed source prefix itself rather than reconstructing it later.
public export
0 r263RunLocatedCore : {name, key, world, error : Type} -> {value : key -> Type} ->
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
        R263LocatedCore block interval))
r263RunLocatedCore protocol nameEq keyEq root owner component packet block distinct =
  case r261InspectLocatedOpening owner packet block of
    Left apart => Left apart
    Right (contact, Left stopped) => Right (Left stopped)
    Right (contact, Right (word ** leading)) =>
      case r261RunLocatedPrefix protocol nameEq keyEq root owner component packet block distinct contact word leading of
        (_, realized, _) => observe word contact leading (r261MeasureRunTarget realized)
  where
    0 observe : (word : List (Action name key value world error, RuleTag)) ->
      transitionCount (traceBeforeBlock block) = S position -> R261AdvancePrefix owner (blockBody block) word ->
      (interval : R261TargetInterval ((LBegin owner, LBeginTag) :: word)
        (r259RunRoot protocol nameEq keyEq root component (S (length word)) packet)) ->
      Either (Not (transitionCount (traceBeforeBlock block) = S position))
        (Either (R261AdvanceStop owner (blockBody block))
          (labels : List (Action name key value world error, RuleTag) **
            target : R261TargetInterval ((LBegin owner, LBeginTag) :: labels)
              (r259RunRoot protocol nameEq keyEq root component (S (length labels)) packet) **
            R263LocatedCore block target))
    observe word contact leading interval = Right (Right (word ** interval **
      r263ReadLocatedCore nameEq keyEq block contact leading interval))

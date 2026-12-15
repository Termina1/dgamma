module DGamma.R261RunLocatedOpening

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5O19CartesianCursorSpike
import DGamma.R258RootCursor
import DGamma.R259ActivationWord
import DGamma.R259PhysicalWord
import DGamma.R259RootRun
import DGamma.R259RunRoot
import DGamma.R259WordRun
import DGamma.R261AdvanceStop
import DGamma.R261InspectLocatedOpening
import DGamma.R261RunLocatedPrefix
import Data.List
import Decidable.Equality

%default total
%unbound_implicits off

||| Contact and the prefix are discovered, not premises of this producer.
||| Refusal preserves separation or the first native body interruption.
public export
0 r261RunLocatedOpening : {name, key, world, error : Type} -> {value : key -> Type} ->
  (protocol : RegistrationProtocol key value world error) -> (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  {initial, final : SystemState name key value world error} -> {source : Transitions initial final} ->
  (root, owner : name) -> (component : Component key value world error) -> {origin, position : Nat} ->
  (packet : R258RootCursor name key world error value protocol nameEq keyEq source root component origin position) ->
  (block : LocatedOpenEpisodeBlock name key world error value nameEq keyEq owner (cursorTrace (rootCursor packet))) ->
  Not (owner = root) -> Either (Not (transitionCount (traceBeforeBlock block) = S position))
    (transitionCount (traceBeforeBlock block) = S position,
      Either (R261AdvanceStop owner (blockBody block))
        (word : List (Action name key value world error, RuleTag) **
          (R259ActivationWord owner False ((LBegin owner, LBeginTag) :: word),
           R259WordRun ((LBegin owner, LBeginTag) :: word)
             (r259RunRoot protocol nameEq keyEq root component (S (length word)) packet),
           R259PhysicalWord (cursorTrace (rootCursor packet)) (S position) ((LBegin owner, LBeginTag) :: word))))
r261RunLocatedOpening protocol nameEq keyEq root owner component packet block distinct =
  case r261InspectLocatedOpening owner packet block of
    Left apart => Left apart
    Right (contact, Left stopped) => Right (contact, Left stopped)
    Right (contact, Right (word ** leading)) => Right (contact, Right (word **
      r261RunLocatedPrefix protocol nameEq keyEq root owner component packet block distinct contact word leading))

module DGamma.R261RunLocatedPrefix

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5O19CartesianCursorSpike
import DGamma.R258RootCursor
import DGamma.R259ActivationWord
import DGamma.R259PhysicalWord
import DGamma.R259RootRun
import DGamma.R259RunRoot
import DGamma.R259WordRun
import DGamma.R260RunMeasuredActivation
import DGamma.R261AdvanceGrammar
import DGamma.R261AdvancePrefix
import DGamma.R261LocatedPhysicalWord
import Data.List
import Decidable.Equality

%default total
%unbound_implicits off

||| The discovered prefix, not a pure whole block, feeds the literal R260
||| producer on the same reached cursor. Its result indexes the actual
||| R259 interpreter and requires no later licenses from the caller.
public export
0 r261RunLocatedPrefix : {name, key, world, error : Type} -> {value : key -> Type} ->
  (protocol : RegistrationProtocol key value world error) -> (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  {initial, final : SystemState name key value world error} -> {source : Transitions initial final} ->
  (root, owner : name) -> (component : Component key value world error) -> {origin, position : Nat} ->
  (packet : R258RootCursor name key world error value protocol nameEq keyEq source root component origin position) ->
  (block : LocatedOpenEpisodeBlock name key world error value nameEq keyEq owner (cursorTrace (rootCursor packet))) ->
  Not (owner = root) -> transitionCount (traceBeforeBlock block) = S position ->
  (word : List (Action name key value world error, RuleTag)) -> R261AdvancePrefix owner (blockBody block) word ->
  (R259ActivationWord owner False ((LBegin owner, LBeginTag) :: word),
    R259WordRun ((LBegin owner, LBeginTag) :: word)
      (r259RunRoot protocol nameEq keyEq root component (S (length word)) packet),
    R259PhysicalWord (cursorTrace (rootCursor packet)) (S position) ((LBegin owner, LBeginTag) :: word))
r261RunLocatedPrefix protocol nameEq keyEq root owner component {position} packet block distinct contact word leading =
  r260RunMeasuredActivation protocol nameEq keyEq root owner component packet distinct ((LBegin owner, LBeginTag) :: word)
    (R259WordBegin (r261AdvanceGrammar leading)) (r261LocatedPhysicalWord block (S position) contact leading)

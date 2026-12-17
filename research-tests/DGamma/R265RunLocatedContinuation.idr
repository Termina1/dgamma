module DGamma.R265RunLocatedContinuation

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5O19CartesianCursorSpike
import DGamma.R258RootCursor
import DGamma.R259RootRun
import DGamma.R259RunRoot
import DGamma.R261AdvanceStop
import DGamma.R261TargetInterval
import DGamma.R263LocatedCore
import DGamma.R263RunLocatedCore
import DGamma.R264ReadReachedSourceFinish
import DGamma.R264SourceFinish
import DGamma.R265ContinueLocated
import DGamma.R265LocatedExtension
import Data.List
import Decidable.Equality

%default total
%unbound_implicits off

||| Use the literal R263 interpreter, keeping non-contact and the first
||| opening/body stop. Its successful result supplies the reached core;
||| neither an alternate target fixture nor a target bundle is an input.
public export
0 r265RunLocatedContinuation : {name, key, world, error : Type} -> {value : key -> Type} ->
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
        original : R264SourceFinish nameEq keyEq owner (sourceCut located) **
          (original = r264ReadReachedSourceFinish nameEq keyEq located, Maybe (R265LocatedExtension located))))
r265RunLocatedContinuation protocol nameEq keyEq root owner component packet block distinct =
  case r263RunLocatedCore protocol nameEq keyEq root owner component packet block distinct of
    Left apart => Left apart
    Right (Left stopped) => Right (Left stopped)
    Right (Right (word ** interval ** located)) => case r265ContinueLocated located of
      (original ** (exact, extension)) => Right (Right (word ** interval ** located ** original ** (exact, extension)))

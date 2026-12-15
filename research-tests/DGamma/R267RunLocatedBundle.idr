module DGamma.R267RunLocatedBundle

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5O19CartesianCursorSpike
import DGamma.R258RootCursor
import DGamma.R259RootRun
import DGamma.R259RunRoot
import DGamma.R261AdvanceStop
import DGamma.R261TargetInterval
import DGamma.R263LocatedCore
import DGamma.R266LocatedAnalysis
import DGamma.R266RunLocatedAnalysis
import DGamma.R267CheckLocatedBundle
import DGamma.R267LocatedCheck
import Data.List
import Decidable.Equality

%default total
%unbound_implicits off

||| Consume exactly the analysis returned by the literal R266 run. The
||| two early refusal channels and the separate source-child release are
||| preserved. This inspects the terminal tape; it does not replay a bundle.
public export
0 r267RunLocatedBundle : {name, key, world, error : Type} -> {value : key -> Type} ->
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
        located : R263LocatedCore block interval ** analysis : R266LocatedAnalysis located ** R267LocatedCheck analysis))
r267RunLocatedBundle protocol nameEq keyEq root owner component packet block distinct =
  case r266RunLocatedAnalysis protocol nameEq keyEq root owner component packet block distinct of
    Left apart => Left apart
    Right (Left stopped) => Right (Left stopped)
    Right (Right (word ** interval ** located ** analysis)) =>
      Right (Right (word ** interval ** located ** analysis ** r267CheckLocatedBundle located analysis))

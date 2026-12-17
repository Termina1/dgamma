module DGamma.R260RunMeasuredActivation

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5O19CartesianCursorSpike
import DGamma.R258RootCursor
import DGamma.R259ActivationWord
import DGamma.R259PhysicalWord
import DGamma.R259RootRun
import DGamma.R259RunRoot
import DGamma.R259WordRun
import DGamma.R259RunActivationInterval
import DGamma.R260LicensePhysicalEpisode
import Data.List
import Decidable.Equality

%default total
%unbound_implicits off

||| On a reached tape, a contiguous, same-actor Begin–Iter*–Finish interval
||| for a foreign actor suffices for the literal R259 interpreter to cross
||| the complete interval. No earlier guards or reached heads are inputs.
public export
0 r260RunMeasuredActivation : {name, key, world, error : Type} -> {value : key -> Type} ->
  (protocol : RegistrationProtocol key value world error) -> (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  {initial, final : SystemState name key value world error} -> {source : Transitions initial final} ->
  (root, actor : name) -> (component : Component key value world error) -> {origin, position : Nat} ->
  (packet : R258RootCursor name key world error value protocol nameEq keyEq source root component origin position) ->
  Not (actor = root) -> (word : List (Action name key value world error, RuleTag)) ->
  R259ActivationWord actor False word -> R259PhysicalWord (cursorTrace (rootCursor packet)) (S position) word ->
  (R259ActivationWord actor False word,
   R259WordRun word (r259RunRoot protocol nameEq keyEq root component (length word) packet),
   R259PhysicalWord (cursorTrace (rootCursor packet)) (S position) word)
r260RunMeasuredActivation protocol nameEq keyEq root actor component packet distinct word grammar sites =
  r259RunActivationInterval protocol nameEq keyEq root actor component packet word grammar
    (r260LicensePhysicalEpisode packet distinct grammar sites)

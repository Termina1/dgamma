module DGamma.R259RunActivationWord

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5O19CartesianCursorSpike
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.R258RootCursor
import DGamma.R259ActivationWord
import DGamma.R259LicensedWord
import DGamma.R259LicensedWordRuns
import DGamma.R259WordRun
import DGamma.R259RootRun
import DGamma.R259RunRoot
import Data.List
import Decidable.Equality

%default total
%unbound_implicits off

||| The grammar alone does not grant applicability. At each successive
||| actual return the head and the earlier checked tag must still agree.
public export
0 r259RunActivationWord : {name, key, world, error : Type} -> {value : key -> Type} ->
  (protocol : RegistrationProtocol key value world error) -> (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  {initial, final : SystemState name key value world error} -> {source : Transitions initial final} ->
  (root, actor : name) -> (component : Component key value world error) -> {origin, position : Nat} ->
  (packet : R258RootCursor name key world error value protocol nameEq keyEq source root component origin position) ->
  (word : List (Action name key value world error, RuleTag)) -> R259ActivationWord actor False word ->
  R259LicensedWord word packet ->
  (R259ActivationWord actor False word, R259WordRun word (r259RunRoot protocol nameEq keyEq root component (length word) packet))
r259RunActivationWord protocol nameEq keyEq root actor component packet word grammar licenses =
  (grammar, r259LicensedWordRuns word licenses (r259RunRoot protocol nameEq keyEq root component (length word) packet))

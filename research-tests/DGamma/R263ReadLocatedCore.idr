module DGamma.R263ReadLocatedCore

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5O19CartesianCursorSpike
import DGamma.R258RootCursor
import DGamma.R259ActivationWord
import DGamma.R259RootRun
import DGamma.R261AdvanceGrammar
import DGamma.R261AdvancePrefix
import DGamma.R261TargetInterval
import DGamma.R262ReachCheckedCore
import DGamma.R263ClearTargetBefore
import DGamma.R263LocatedCore
import DGamma.R263SplitSourceBody
import Decidable.Equality

%default total
%unbound_implicits off

||| Join the source observation and target interval at the common word.
||| No residue is inferred from the word or from the target tape.
public export
0 r263ReadLocatedCore : {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} -> (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  {initial, final : SystemState name key value world error} -> {source : Transitions initial final} ->
  {root, owner : name} -> {component : Component key value world error} -> {origin, position, fuel : Nat} ->
  {packet : R258RootCursor name key world error value protocol nameEq keyEq source root component origin position} ->
  {run : R259RootRun fuel packet} -> {word : List (Action name key value world error, RuleTag)} ->
  (block : LocatedOpenEpisodeBlock name key world error value nameEq keyEq owner (cursorTrace (rootCursor packet))) ->
  transitionCount (traceBeforeBlock block) = S position -> R261AdvancePrefix owner (blockBody block) word ->
  (interval : R261TargetInterval ((LBegin owner, LBeginTag) :: word) run) -> R263LocatedCore block interval
r263ReadLocatedCore nameEq keyEq block contact leading interval =
  case r262ReachCheckedCore nameEq keyEq interval (R259WordBegin (r261AdvanceGrammar leading)) of
    (cut ** (opened, checkedRoot)) => MkR263LocatedCore {block} {interval} contact leading
      (r263SplitSourceBody leading) Refl cut opened checkedRoot
      (r263ClearTargetBefore nameEq (targetTerminal interval) block contact cut)

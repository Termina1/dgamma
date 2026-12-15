module DGamma.R262ReachCheckedCore

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5O19CartesianCursorSpike
import DGamma.R258RootCursor
import DGamma.R259ActivationWord
import DGamma.R259RootRun
import DGamma.R261TargetInterval
import DGamma.R262AlignTargetCut
import DGamma.R262OpenedCore
import DGamma.R262ReadOpenedCore
import DGamma.R262ReadTargetRoot
import DGamma.R262SplitTargetInterval
import DGamma.R262TargetCut
import Decidable.Equality

%default total
%unbound_implicits off

||| Use a successful R261 interval and its grammar to read the checked
||| activation and root on that interpreter's actual terminal cursor.
public export
0 r262ReachCheckedCore : {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} -> (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  {initial, final : SystemState name key value world error} -> {source : Transitions initial final} ->
  {root : name} -> {component : Component key value world error} -> {origin, position, fuel : Nat} ->
  {packet : R258RootCursor name key world error value protocol nameEq keyEq source root component origin position} ->
  {run : R259RootRun fuel packet} -> {owner : name} -> {word : List (Action name key value world error, RuleTag)} ->
  (interval : R261TargetInterval ((LBegin owner, LBeginTag) :: word) run) ->
  R259ActivationWord owner False ((LBegin owner, LBeginTag) :: word) ->
  (cut : R262TargetCut (cursorTrace (rootCursor (targetRootCursor interval))) position ((LBegin owner, LBeginTag) :: word) root component **
    (R262OpenedCore nameEq keyEq owner (targetCore cut),
     checkedApplyAction @{nameEq} @{keyEq} (OInsert root Root component) (rightCut cut) = Just (OInsertTag, rootEnd cut)))
r262ReachCheckedCore {owner} nameEq keyEq interval (R259WordBegin bodyGrammar) =
  readCut (r262SplitTargetInterval interval)
  where
    0 readCut : (cut : R262TargetCut (cursorTrace (rootCursor (targetRootCursor interval))) position
        ((LBegin owner, LBeginTag) :: word) root component) ->
      (actual : R262TargetCut (cursorTrace (rootCursor (targetRootCursor interval))) position
        ((LBegin owner, LBeginTag) :: word) root component **
        (R262OpenedCore nameEq keyEq owner (targetCore actual),
         checkedApplyAction @{nameEq} @{keyEq} (OInsert root Root component) (rightCut actual) = Just (OInsertTag, rootEnd actual)))
    readCut cut = case r262AlignTargetCut interval cut of
      (_, core, suffix) => (cut ** (r262ReadOpenedCore nameEq keyEq owner bodyGrammar (targetCoreWord cut) core,
        r262ReadTargetRoot nameEq keyEq cut suffix))

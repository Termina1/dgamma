module DGamma.R270ReadLocatedControls

import Data.List
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5O19CartesianCursorSpike
import DGamma.R258RootCursor
import DGamma.R259RootRun
import DGamma.R261TargetInterval
import DGamma.R263LocatedCore
import DGamma.R264ReadReachedSourceFinish
import DGamma.R266ContinuationFor
import DGamma.R266LocatedAnalysis
import DGamma.R266OpeningHistory
import DGamma.R266ReleaseForPrefix
import DGamma.R267CheckedForPrefix
import DGamma.R267LocatedCheck
import DGamma.R267MappedForPrefix
import DGamma.R269CheckLocated
import DGamma.R269PrefixAdmission
import DGamma.R269PrefixCheck
import DGamma.R270ControlsForPrefix
import DGamma.R270LocatedWindow
import DGamma.R270ReadLocatedWindow
import DGamma.R270ReadPrefixControls
import DGamma.R270WindowForPrefix

%default total
%unbound_implicits off

||| Assemble from stored R267 phases and the computed native join under
||| the same R269 admission that licenses the selected-release check.
public export
0 r270ReadLocatedControls : {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} -> {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {initial, final : SystemState name key value world error} -> {source : Transitions initial final} ->
  {root, owner : name} -> {component : Component key value world error} -> {origin, position, fuel : Nat} ->
  {packet : R258RootCursor name key world error value protocol nameEq keyEq source root component origin position} ->
  {run : R259RootRun fuel packet} -> {word : List (Action name key value world error, RuleTag)} ->
  {block : LocatedOpenEpisodeBlock name key world error value nameEq keyEq owner (cursorTrace (rootCursor packet))} ->
  {interval : R261TargetInterval ((LBegin owner, LBeginTag) :: word) run} ->
  (located : R263LocatedCore block interval) -> (analysis : R266LocatedAnalysis located) -> (checked : R267LocatedCheck analysis) ->
  R269PrefixAdmission (targetRootCursor interval) (r264ReadReachedSourceFinish nameEq keyEq located) (residualWalk analysis) ->
  R270LocatedWindow located analysis checked
r270ReadLocatedControls {nameEq} {keyEq} {packet} {block} {interval} located analysis checked admission =
  pack (r270ReadLocatedWindow located analysis checked admission)
  where
    0 pack : R270WindowForPrefix packet (targetRootCursor interval) (r266OpeningHistory (targetTerminal interval))
      (prefixToBlockOpening block) (r264ReadReachedSourceFinish nameEq keyEq located) (residualWalk analysis) (mappedBundleCells checked) ->
      R270LocatedWindow located analysis checked
    pack window = (window **
      (r270ReadPrefixControls packet (targetRootCursor interval) (r266OpeningHistory (targetTerminal interval))
        (prefixToBlockOpening block) (r264ReadReachedSourceFinish nameEq keyEq located) (residualWalk analysis)
        (mappedBundleCells checked) (checkedBundleCells checked) window,
       r269CheckLocated located analysis checked admission))

module DGamma.R270ReadLocatedWindow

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
import DGamma.R267LocatedCheck
import DGamma.R267MappedForPrefix
import DGamma.R269OwnerOpeningContact
import DGamma.R269PrefixAdmission
import DGamma.R270ReadPrefixWindow
import DGamma.R270WindowForPrefix

%default total
%unbound_implicits off

||| Use the actual located/analysis/checked triple of R268. The exact
||| admission premise is on that triple's walk, not a second run.
public export
0 r270ReadLocatedWindow : {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} -> {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {initial, final : SystemState name key value world error} -> {source : Transitions initial final} ->
  {root, owner : name} -> {component : Component key value world error} -> {origin, position, fuel : Nat} ->
  {packet : R258RootCursor name key world error value protocol nameEq keyEq source root component origin position} ->
  {run : R259RootRun fuel packet} -> {word : List (Action name key value world error, RuleTag)} ->
  {block : LocatedOpenEpisodeBlock name key world error value nameEq keyEq owner (cursorTrace (rootCursor packet))} ->
  {interval : R261TargetInterval ((LBegin owner, LBeginTag) :: word) run} ->
  (located : R263LocatedCore block interval) -> (analysis : R266LocatedAnalysis located) -> (checked : R267LocatedCheck analysis) ->
  R269PrefixAdmission (targetRootCursor interval) (r264ReadReachedSourceFinish nameEq keyEq located) (residualWalk analysis) ->
  R270WindowForPrefix packet (targetRootCursor interval) (r266OpeningHistory (targetTerminal interval)) (prefixToBlockOpening block)
    (r264ReadReachedSourceFinish nameEq keyEq located) (residualWalk analysis) (mappedBundleCells checked)
r270ReadLocatedWindow {nameEq} {keyEq} {block} {interval} located analysis checked admission =
  r270ReadPrefixWindow interval (prefixToBlockOpening block) (r269OwnerOpeningContact located)
    (r264ReadReachedSourceFinish nameEq keyEq located) (residualWalk analysis) (mappedBundleCells checked) admission

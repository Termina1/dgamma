module DGamma.R269CheckLocated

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
import DGamma.R267LocatedCheck
import DGamma.R267MappedForPrefix
import DGamma.R269CheckPrefix
import DGamma.R269OwnerOpeningContact
import DGamma.R269PrefixAdmission
import DGamma.R269PrefixCheck
import DGamma.R269SourceOwnerAt

%default total
%unbound_implicits off

||| Use the same located/analysis/checked triple as the R268 reader.
||| Admission is the only additional input, on that exact residual walk.
public export
0 r269CheckLocated : {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} -> {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {initial, final : SystemState name key value world error} -> {source : Transitions initial final} ->
  {root, owner : name} -> {component : Component key value world error} -> {origin, position, fuel : Nat} ->
  {packet : R258RootCursor name key world error value protocol nameEq keyEq source root component origin position} ->
  {run : R259RootRun fuel packet} -> {word : List (Action name key value world error, RuleTag)} ->
  {block : LocatedOpenEpisodeBlock name key world error value nameEq keyEq owner (cursorTrace (rootCursor packet))} ->
  {interval : R261TargetInterval ((LBegin owner, LBeginTag) :: word) run} ->
  (located : R263LocatedCore block interval) -> (analysis : R266LocatedAnalysis located) -> (checked : R267LocatedCheck analysis) ->
  R269PrefixAdmission (targetRootCursor interval) (r264ReadReachedSourceFinish nameEq keyEq located) (residualWalk analysis) ->
  R269PrefixCheck packet (targetRootCursor interval) (r266OpeningHistory (targetTerminal interval)) (prefixToBlockOpening block)
    (r264ReadReachedSourceFinish nameEq keyEq located) (residualWalk analysis) (releaseReadback analysis) (mappedBundleCells checked)
r269CheckLocated {nameEq} {keyEq} {block} {interval} located analysis checked admission =
  r269CheckPrefix interval (prefixToBlockOpening block) (r269OwnerOpeningContact located) (r269SourceOwnerAt located)
    (r264ReadReachedSourceFinish nameEq keyEq located) (residualWalk analysis) (releaseReadback analysis) (mappedBundleCells checked) admission

module DGamma.R269SourceOwnerAt

import Decidable.Equality
import DGamma.Calculus
import DGamma.Metatheory
import DGamma.CP3
import DGamma.CP5O19CartesianCursorSpike
import DGamma.CP5O19SurfaceSpike
import DGamma.R258RootCursor
import DGamma.R259RootRun
import DGamma.R261TargetInterval
import DGamma.R263LocatedCore

%default total
%unbound_implicits off

||| The source body starts after the actual root and then the checked Begin.
public export
0 r269SourceOwnerAt : {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} -> {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {initial, final : SystemState name key value world error} -> {source : Transitions initial final} ->
  {root, owner : name} -> {component : Component key value world error} -> {origin, position, fuel : Nat} ->
  {packet : R258RootCursor name key world error value protocol nameEq keyEq source root component origin position} ->
  {run : R259RootRun fuel packet} -> {word : List (Action name key value world error, RuleTag)} ->
  {block : LocatedOpenEpisodeBlock name key world error value nameEq keyEq owner (cursorTrace (rootCursor packet))} ->
  {interval : R261TargetInterval ((LBegin owner, LBeginTag) :: word) run} ->
  (located : R263LocatedCore block interval) -> transitionCount (prefixToBlockOpening block) = S (S position)
r269SourceOwnerAt {block} located = trans
  (transitionPrefixLength (traceBeforeBlock block) (beginTransition (blockOpening block))) (cong S (sourceContact located))

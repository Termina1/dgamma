module DGamma.R289TerminalRefusal

import Data.Nat
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5O19CartesianCursorSpike
import DGamma.CP5O19SurfaceSpike
import DGamma.R279BodyOrchestrationAt
import DGamma.R281ReachedOARefusal
import DGamma.R284CertifiedOA
import DGamma.R285PhysicalAttempt
import DGamma.R285ReplayPhysicalOA
import DGamma.R285StoredOrdinal

%default total
%unbound_implicits off

||| At a local veto expose the inner call's exact refusal. No fact
||| about tape end, exterior, noncontact, or success is returned here.
public export
0 R289TerminalRefusal :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {leftOwner, rightOwner : name} ->
  {first, sourceLast, l0, l1 : SystemState name key value world error} ->
  {source : Transitions first sourceLast} ->
  {leftBlock : LocatedOpenEpisodeBlock name key world error value nameEq keyEq leftOwner source} ->
  {leftCell : Transition l0 l1} ->
  (prior : O19ReachedCursor name key world error value protocol nameEq keyEq source) ->
  (role : R279BodyOrchestrationAt leftBlock leftCell) ->
  (left : LocatedActionOccurrence (transitionAction leftCell) (cursorTrace prior)) ->
  (block : LocatedOpenEpisodeBlock name key world error value nameEq keyEq rightOwner source) ->
  R285PhysicalAttempt prior left block -> Type
R289TerminalRefusal {rightOwner} prior role left _ (Right (_ ** right ** (_, Right (_ ** (_, _, Left (Right reason)))))) =
  r285ReplayPhysicalOA prior role rightOwner left right = Left (Right reason)
R289TerminalRefusal _ _ _ _ _ = Void

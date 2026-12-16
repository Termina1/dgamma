module DGamma.R285TryPhysical

import Data.Nat
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5O19CartesianCursorSpike
import DGamma.CP5O19SurfaceSpike
import DGamma.R273TestBlockRange
import DGamma.R279BodyOrchestrationAt
import DGamma.R281ReachedOARefusal
import DGamma.R284CertifiedOA
import DGamma.R284PhysicalSuccessor
import DGamma.R285PendingLeft
import DGamma.R285PhysicalAttempt
import DGamma.R285ReplayPhysicalOA
import DGamma.R285StoredOrdinal
import DGamma.R286VetoAtOffset
import DGamma.R289PhysicalProjection
import DGamma.R289ReadCertifiedTerminal
import DGamma.R289TerminalRefusal

%default total
%unbound_implicits off

||| Inspect just the actual suffix head after the authenticated control.
||| Screen its original physical block window before dispatching once.
||| A wrong rule, owner, parent, or alias at that hit is not skipped.
export
0 r285TryPhysical :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {leftOwner, rightOwner : name} ->
  {first, sourceLast, l0, l1 : SystemState name key value world error} ->
  {source : Transitions first sourceLast} ->
  {leftBlock : LocatedOpenEpisodeBlock name key world error value nameEq keyEq leftOwner source} ->
  {leftCell : Transition l0 l1} ->
  (prior : O19ReachedCursor name key world error value protocol nameEq keyEq source) ->
  (role : R279BodyOrchestrationAt leftBlock leftCell) ->
  (pending : R285PendingLeft prior role) ->
  (rightBlock : LocatedOpenEpisodeBlock name key world error value nameEq keyEq rightOwner source) ->
  R285PhysicalAttempt prior (pendingHit pending) rightBlock
r285TryPhysical prior role pending rightBlock =
  r289PhysicalProjection prior role pending rightBlock

||| Read the stored inner refusal only at the observed local stop of
||| this projected dispatcher. No branch equation is exported.
export
0 r289ReadPhysicalTerminal :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {leftOwner, rightOwner : name} ->
  {first, sourceLast, l0, l1 : SystemState name key value world error} ->
  {source : Transitions first sourceLast} ->
  {leftBlock : LocatedOpenEpisodeBlock name key world error value nameEq keyEq leftOwner source} ->
  {leftCell : Transition l0 l1} ->
  (prior : O19ReachedCursor name key world error value protocol nameEq keyEq source) ->
  (role : R279BodyOrchestrationAt leftBlock leftCell) ->
  (pending : R285PendingLeft prior role) ->
  (rightBlock : LocatedOpenEpisodeBlock name key world error value nameEq keyEq rightOwner source) ->
  (spent : Nat) -> (attempt : R285PhysicalAttempt prior (pendingHit pending) rightBlock) ->
  (0 observed : r285TryPhysical prior role pending rightBlock = attempt) ->
  (0 stop : R286VetoAtOffset {prior} {left = pendingHit pending} {rightBlock} spent attempt) ->
  R289TerminalRefusal prior role (pendingHit pending) rightBlock attempt
r289ReadPhysicalTerminal prior role pending rightBlock spent attempt observed stop =
  r289ReadCertifiedTerminal prior role pending rightBlock spent attempt observed stop

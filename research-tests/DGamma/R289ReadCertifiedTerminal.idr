module DGamma.R289ReadCertifiedTerminal

import Data.Nat
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5O19CartesianCursorSpike
import DGamma.CP5O19SurfaceSpike
import DGamma.R279BodyOrchestrationAt
import DGamma.R281ReachedOARefusal
import DGamma.R284CertifiedOA
import DGamma.R285PendingLeft
import DGamma.R285PhysicalAttempt
import DGamma.R285ReplayPhysicalOA
import DGamma.R285StoredOrdinal
import DGamma.R286VetoAtOffset
import DGamma.R289CertifiedTryPhysical
import DGamma.R289PhysicalProjection
import DGamma.R289PhysicalReadback
import DGamma.R289TerminalRefusal

%default total
%unbound_implicits off

||| Refine an observation of the new projection, only at its charged
||| local veto. The supplied equality identifies the returned attempt;
||| it is not an equation about how any historic dispatcher branches.
public export
0 r289ReadCertifiedTerminal :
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
  (0 observed : r289PhysicalProjection prior role pending rightBlock = attempt) ->
  (0 stop : R286VetoAtOffset {prior} {left = pendingHit pending} {rightBlock} spent attempt) ->
  R289TerminalRefusal prior role (pendingHit pending) rightBlock attempt
r289ReadCertifiedTerminal {name} {key} {world} {error} {value}
    prior role pending rightBlock spent attempt observed stop =
  read (pendingHit pending) attempt stop
    (replace {p = R289PhysicalReadback prior role (pendingHit pending) rightBlock} observed
      (DPair.snd (r289CertifiedTryPhysical prior role pending rightBlock)))
  where
    0 read :
      (left : LocatedActionOccurrence (transitionAction leftCell) (cursorTrace prior)) ->
      (seen : R285PhysicalAttempt prior left rightBlock) ->
      R286VetoAtOffset {prior} {left} {rightBlock} spent seen ->
      R289PhysicalReadback prior role left rightBlock seen ->
      R289TerminalRefusal prior role left rightBlock seen
    read _ (Left _) no _ = no
    read _ (Right (_ ** _ ** (_, Left _))) no _ = no
    read _ (Right (_ ** _ ** (_, Right (_ ** (_, _, Right _))))) no _ = no
    read _ (Right (_ ** _ ** (_, Right (_ ** (_, _, Left (Left _)))))) no _ = no
    read _ (Right (_ ** _ ** (_, Right (_ ** (_, _, Left (Right _)))))) _ inner = inner

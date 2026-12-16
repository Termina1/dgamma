module DGamma.R292CertifiedReportStop

import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.Metatheory
import DGamma.CP5O19CartesianCursorSpike
import DGamma.R279BodyOrchestrationAt
import DGamma.R285PendingLeft
import DGamma.R292MeasuredStopAt
import DGamma.R292NativeSiteRows

%default total
%unbound_implicits off

||| Evidence on one charged report stop. It retains the measured stop
||| (including both observations), matches its numeric remaining charge
||| to the report's, and reads rows at precisely its stored hit.
public export
record R292CertifiedReportStop
  {name, key, world, error : Type} {value : key -> Type}
  {protocol : RegistrationProtocol key value world error}
  {nameEq : DecEq name} {keyEq : DecEq key} {leftOwner, rightOwner : name}
  {first, final, a, b : SystemState name key value world error} {source : Transitions first final}
  {leftBlock : LocatedOpenEpisodeBlock name key world error value nameEq keyEq leftOwner source}
  {leftCell : Transition a b}
  (prior : O19ReachedCursor name key world error value protocol nameEq keyEq source)
  (role : R279BodyOrchestrationAt leftBlock leftCell)
  (pending : R285PendingLeft prior role)
  (block : LocatedOpenEpisodeBlock name key world error value nameEq keyEq rightOwner source)
  (spent, reportUnused : Nat) where
  constructor MkR292CertifiedReportStop
  measuredStop : R292MeasuredStopAt prior role pending block spent
  0 unusedExact : stoppedUnused measuredStop = reportUnused
  0 measuredRows : R292NativeSiteRows prior (stoppedHit measuredStop) rightOwner

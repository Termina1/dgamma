module DGamma.R285SweepResidue

import Data.List
import Data.Nat
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5O19CartesianCursorSpike
import DGamma.CP5O19SurfaceSpike
import DGamma.R279BodyOrchestrationAt
import DGamma.R281ReachedOARefusal
import DGamma.R281ReachedOASuccess
import DGamma.R282HopHistory
import DGamma.R284CertifiedOA
import DGamma.R284MovedLeftSite
import DGamma.R285DidSeal
import DGamma.R285PendingLeft
import DGamma.R285PhysicalAttempt
import DGamma.R285StoredOrdinal
import DGamma.R285Sweep
import DGamma.R285SweepLast
import DGamma.R285SweepSites
import DGamma.R285TryPhysical

%default total
%unbound_implicits off

||| Inspect why the sweep stopped, on its actual terminal tape. Each
||| seal spends one unit; a blocked probe spends no success unit and
||| leaves the exact first failed outcome at positive remaining fuel.
public export
0 r285SweepResidue :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {leftOwner, rightOwner : name} ->
  {first, sourceLast, l0, l1 : SystemState name key value world error} -> {source : Transitions first sourceLast} ->
  {leftBlock : LocatedOpenEpisodeBlock name key world error value nameEq keyEq leftOwner source} ->
  {leftCell : Transition l0 l1} -> {role : R279BodyOrchestrationAt leftBlock leftCell} ->
  {rightBlock : LocatedOpenEpisodeBlock name key world error value nameEq keyEq rightOwner source} ->
  {fuel : Nat} -> {prior : O19ReachedCursor name key world error value protocol nameEq keyEq source} ->
  {pending : R285PendingLeft prior role} -> (run : R285Sweep role rightBlock fuel prior pending) ->
  (remaining : Nat **
    (length (r285SweepSites run) + remaining = fuel,
     Either (remaining = Z)
       (unused : Nat ** (remaining = S unused,
         (attempt : R285PhysicalAttempt (DPair.fst (r285SweepLast run))
            (pendingHit (DPair.snd (r285SweepLast run))) rightBlock **
          (r285DidSeal {prior = DPair.fst (r285SweepLast run)}
             {left = pendingHit (DPair.snd (r285SweepLast run))} {rightBlock} attempt = False,
           r285TryPhysical (DPair.fst (r285SweepLast run)) role (DPair.snd (r285SweepLast run)) rightBlock = attempt))))))
r285SweepResidue R285FuelEnd = (Z ** (Refl, Left Refl))
r285SweepResidue (R285Blocked {fuel = unused} attempt stopped observed) =
  (S unused ** (Refl, Right (unused ** (Refl, (attempt ** (stopped, observed))))))
r285SweepResidue (R285Advanced _ _ _ _ _ _ _ _ _ _ rest) =
  case r285SweepResidue rest of
    (remaining ** (charged, residue)) => (remaining ** (cong S charged, residue))

module DGamma.R286ExactOriginalScope

import Data.List
import Data.List.Quantifiers
import Data.Nat
import Decidable.Equality
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5O19CartesianCursorSpike
import DGamma.CP5O19CartesianSitePlanSpike
import DGamma.CP5O19ExpandedControlReplaySpike
import DGamma.CP5O19SurfaceSpike
import DGamma.CP5UniqueRawNameInsertions
import DGamma.R259ActivationKind
import DGamma.R259ReadActivation
import DGamma.R264ControlRow
import DGamma.R279BodyOrchestrationAt
import DGamma.R281ReachedLeftRefusal
import DGamma.R281ReachedOARefusal
import DGamma.R281ReachedOASuccess
import DGamma.R282HopHistory
import DGamma.R284CertifiedOA
import DGamma.R285DidSeal
import DGamma.R285OriginalRoleHit
import DGamma.R285PendingLeft
import DGamma.R285PhysicalAttempt
import DGamma.R285StoredOrdinal
import DGamma.R285Sweep
import DGamma.R285SweepLast
import DGamma.R285SweepLeftDisplacement
import DGamma.R285SweepResidue
import DGamma.R285SweepSites
import DGamma.R285TryPhysical
import DGamma.R286InitialPending
import DGamma.R286ClassifyStoppedAttempt
import DGamma.R286OpenOffsetBound
import DGamma.R286SerialSweepPrefix
import DGamma.R286VetoAtOffset

%default total
%unbound_implicits off

||| On the original identity seed in contact with the selected opening,
||| the R285 sweep either crosses the entire literal original right-block
||| interval or reaches its first real local veto at the next original
||| offset. The blocked probe spends no success unit.
public export
0 r286ExactOriginalScope :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {leftOwner, rightOwner : name} ->
  {first, sourceLast, l0, l1 : SystemState name key value world error} -> {source : Transitions first sourceLast} ->
  {leftBlock : LocatedOpenEpisodeBlock name key world error value nameEq keyEq leftOwner source} ->
  {leftCell : Transition l0 l1} ->
  (bundle : ReplayInvariantBundle name key world error value protocol nameEq keyEq source) ->
  (0 unique : UniqueRawNameInsertions name key world error value nameEq keyEq source) ->
  (role : R279BodyOrchestrationAt leftBlock leftCell) ->
  (rightBlock : LocatedOpenEpisodeBlock name key world error value nameEq keyEq rightOwner source) ->
  S (locatedActionOrdinal (r285OriginalRoleHit role)) = transitionCount (traceBeforeBlock rightBlock) ->
  (run : R285Sweep role rightBlock (actorBlockTransitionCount rightBlock)
    (o19InitialCursor nameEq keyEq protocol source bundle unique) (r286InitialPending bundle unique role)) ->
  (map (\site => Builtin.snd (Builtin.snd site)) (r285SweepSites run) =
     iterateN (length (r285SweepSites run)) S (transitionCount (traceBeforeBlock rightBlock)),
   Either (length (r285SweepSites run) = actorBlockTransitionCount rightBlock)
     (unused : Nat ** (length (r285SweepSites run) + S unused = actorBlockTransitionCount rightBlock,
       (attempt : R285PhysicalAttempt (DPair.fst (r285SweepLast run)) (pendingHit (DPair.snd (r285SweepLast run))) rightBlock **
         (r285TryPhysical (DPair.fst (r285SweepLast run)) role (DPair.snd (r285SweepLast run)) rightBlock = attempt,
          R286VetoAtOffset {prior = DPair.fst (r285SweepLast run)}
            {left = pendingHit (DPair.snd (r285SweepLast run))} {rightBlock} (length (r285SweepSites run)) attempt)))))
r286ExactOriginalScope bundle unique role rightBlock contact run =
  case r286SerialSweepPrefix run [] of
    (serial, finalSites) =>
      (trans serial (cong (iterateN spent S) contact),
       case r285SweepResidue run of
         (remaining ** (charged, Left empty)) =>
           Left (trans (sym (plusZeroRightNeutral spent)) (trans (cong (spent +) (sym empty)) charged))
         (remaining ** (charged, Right (unused ** (positive, (attempt ** (stopped, observed)))))) =>
           Right (unused ** (trans (cong (spent +) (sym positive)) charged,
             (attempt ** (observed,
               r286ClassifyStoppedAttempt (DPair.fst (r285SweepLast run)) (pendingHit (DPair.snd (r285SweepLast run))) rightBlock spent
                 terminalAt (r286OpenOffsetBound spent unused (actorBlockTransitionCount rightBlock)
                   (trans (cong (spent +) (sym positive)) charged)) finalSites attempt stopped)))))
  where
    0 spent : Nat
    spent = length (r285SweepSites run)

    0 terminalAt : S (locatedActionOrdinal (pendingHit (DPair.snd (r285SweepLast run)))) =
      transitionCount (traceBeforeBlock rightBlock) + spent
    terminalAt = trans (cong S (r285SweepLeftDisplacement run))
      (trans (plusSuccRightSucc spent (locatedActionOrdinal (r285OriginalRoleHit role)))
        (trans (cong (spent +) contact) (plusCommutative spent (transitionCount (traceBeforeBlock rightBlock)))))

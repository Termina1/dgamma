module DGamma.R290ContactDisposition

import Data.List
import Data.List.Quantifiers
import Data.Nat
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.Metatheory
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5O19CartesianCursorSpike
import DGamma.CP5O19SurfaceSpike
import DGamma.CP5UniqueRawNameInsertions
import DGamma.R279BodyOrchestrationAt
import DGamma.R279CoreOrchestrationCell
import DGamma.R279BundleOrchestrationCell
import DGamma.R285OriginalRoleHit
import DGamma.R285PendingLeft
import DGamma.R285PhysicalAttempt
import DGamma.R285Sweep
import DGamma.R285SweepLast
import DGamma.R285SweepSites
import DGamma.R285TryPhysical
import DGamma.R286InitialPending
import DGamma.R286VetoAtOffset
import DGamma.R288OriginalPaperAt
import DGamma.R289FirstOrchestration
import DGamma.R289TerminalRefusal
import DGamma.R290NativeRoleAt

%default total
%unbound_implicits off

||| Additional evidence at a measured contact. The two native birth
||| indices already retain all the birth evidence and make no sweep
||| success assertion. The control index requires the entire C03 result.
public export
0 R290ContactDisposition :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {leftOwner, rightOwner : name} ->
  {first, sourceLast, l0, l1 : SystemState name key value world error} -> {source : Transitions first sourceLast} ->
  {leftBlock : LocatedOpenEpisodeBlock name key world error value nameEq keyEq leftOwner source} ->
  {leftCell : Transition l0 l1} ->
  (bundle : ReplayInvariantBundle name key world error value protocol nameEq keyEq source) ->
  (0 unique : UniqueRawNameInsertions name key world error value nameEq keyEq source) ->
  (role : R279BodyOrchestrationAt leftBlock leftCell) ->
  (block : LocatedOpenEpisodeBlock name key world error value nameEq keyEq rightOwner source) ->
  (0 contact : S (locatedActionOrdinal (r285OriginalRoleHit role)) = transitionCount (traceBeforeBlock block)) ->
  (run : R285Sweep role block (actorBlockTransitionCount block)
    (o19InitialCursor nameEq keyEq protocol source bundle unique) (r286InitialPending bundle unique role)) ->
  R290NativeRoleAt (orchestrationOrigin role) -> Type
R290ContactDisposition {nameEq} {keyEq} {leftOwner} {leftCell} _ _ role block _ run native =
  read (orchestrationOrigin role) native
  where
    0 read :
      (seen : Either (OccursIn leftCell (originalCore role), R279CoreOrchestrationCell nameEq keyEq leftOwner leftCell)
        (OccursIn leftCell (originalBundle role), R279BundleOrchestrationCell nameEq keyEq leftOwner (originalCore role) leftCell)) ->
      R290NativeRoleAt seen -> Type
    read _ (R290CoreBirthAt _ _ _ _) = Unit
    read _ (R290AttachedBirthAt _ _ _ _ _ _) = Unit
    read _ (R290ControlAt _ _ _ _ _) =
        (map (\site => Builtin.snd (Builtin.snd site)) (r285SweepSites run) =
           iterateN (length (r285SweepSites run)) S (transitionCount (traceBeforeBlock block)),
         All (R288OriginalPaperAt block)
           (iterateN (length (r285SweepSites run)) S (transitionCount (traceBeforeBlock block))),
         Either (length (r285SweepSites run) = actorBlockTransitionCount block)
           (unused : Nat ** (length (r285SweepSites run) + S unused = actorBlockTransitionCount block,
             (attempt : R285PhysicalAttempt (DPair.fst (r285SweepLast run)) (pendingHit (DPair.snd (r285SweepLast run))) block **
               (r285TryPhysical (DPair.fst (r285SweepLast run)) role (DPair.snd (r285SweepLast run)) block = attempt,
                R286VetoAtOffset {prior = DPair.fst (r285SweepLast run)}
                  {left = pendingHit (DPair.snd (r285SweepLast run))} {rightBlock = block} (length (r285SweepSites run)) attempt,
                (R289TerminalRefusal (DPair.fst (r285SweepLast run)) role (pendingHit (DPair.snd (r285SweepLast run))) block attempt,
                 R289FirstOrchestration (DPair.fst (r285SweepLast run)) (pendingHit (DPair.snd (r285SweepLast run))) block
                   (length (r285SweepSites run)) attempt))))))

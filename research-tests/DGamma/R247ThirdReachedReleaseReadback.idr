module DGamma.R247ThirdReachedReleaseReadback

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP4DeletionGenerationScan
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5O19ExpandedControlReplaySpike
import DGamma.CP5O19ReplayObservationSpike
import DGamma.CP5UniqueRawNameInsertions
import DGamma.R222SerialCheckedReplay
import DGamma.R242Segments
import DGamma.R243OwnerBoundary
import DGamma.R244TerminalFinite
import DGamma.R244TerminalSwap
import DGamma.R244ThirdSuffixWord
import DGamma.R245ReplayCutFactorization
import DGamma.R245ThirdWindowCut
import DGamma.R245ThirdWindowOperational
import DGamma.R246ControlBirthReadback
import DGamma.R246WindowControlScanner
import DGamma.R246WindowLinkedControl
import DGamma.R247ControlPhase
import DGamma.R247ReadControlPhase
import DGamma.R247ThirdReachedReleaseSite
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

||| Lift an independently found reached release, then read both scanner
||| stamps through the actual linked seals. The reached Remove phase
||| follows from the actual checked removal, not from either generation
||| metadata or an original release certificate.
public export
0 r247ThirdReachedReleaseReadback :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (protocol : RegistrationProtocol key value world error) -> (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  {initial, sourceEnd, coreStart, cut, oldTailStart, originalEnd : SystemState name key value world error} ->
  {source : Transitions initial sourceEnd} -> {earlier : Transitions initial coreStart} -> {core : Transitions coreStart cut} ->
  {originalTail : Transitions oldTailStart originalEnd} -> {owner, actor, root : name} -> {component : Component key value world error} ->
  (window : R245ThirdWindowCut name key world error value protocol nameEq keyEq source earlier core originalTail actor root component) ->
  ReplayInvariantBundle name key world error value protocol nameEq keyEq source ->
  UniqueRawNameInsertions name key world error value nameEq keyEq source ->
  (release : AttachedRelease name key world error value nameEq owner (ownerBeforeLast (terminalBoundary (windowThirdNode window))) component) ->
  (hit : LocatedActionOccurrence (ORemove (releasedChild release)) (swappedTrace (terminalResult (windowThirdNode window))) **
    oldStamp : RegistrationGeneration name ** newStamp : RegistrationGeneration name **
    (locatedActionOrdinal hit = transitionCount earlier + locatedActionOrdinal (releaseOccurrence release),
     lookupCurrentGeneration @{nameEq} (releasedChild release) (scanFinalLive (scanGenerations nameEq Z [] (beforeActionOccurrence
       (replayActionOrigin (finiteDerivationOccurrenceCorrespondence (DPair.fst (r245ThirdWindowOperational window))) hit)))) = Just oldStamp,
     lookupCurrentGeneration @{nameEq} (releasedChild release) (scanFinalLive (scanGenerations nameEq Z [] (beforeActionOccurrence hit))) = Just newStamp,
     generationForward (replayGenerationRenaming (finiteDerivationOccurrenceCorrespondence (DPair.fst (r245ThirdWindowOperational window)))) oldStamp = newStamp,
     generationBackward (replayGenerationRenaming (finiteDerivationOccurrenceCorrespondence (DPair.fst (r245ThirdWindowOperational window)))) newStamp = oldStamp,
     R247ControlPhase nameEq {controlled = releasedChild release} LocalRemove (actionBeforeState hit) (actionAfterState hit)
       (transitionTag (locatedTransition hit)) (releasedFiber release)))
r247ThirdReachedReleaseReadback {name} {key} {world} {error} {value} protocol nameEq keyEq window bundle unique release =
  case r247ThirdReachedReleaseSite (windowThirdNode window) release of
    (hit ** (state, ordinal, _)) => case r246WindowControlScanner protocol nameEq keyEq window bundle unique (releasedChild release) LocalRemove hit of
      (oldStamp ** newStamp ** (oldScan, newScan, forward, backward)) =>
        (hit ** oldStamp ** newStamp ** (ordinal, oldScan, newScan, forward, backward,
          r247ReadControlPhase nameEq keyEq (replayAligned (swappedPremises (terminalResult (windowThirdNode window))))
            (releasedChild release) LocalRemove hit (releasedFiber release)
            (replace {p = \at => lookupFiber @{nameEq} (releasedChild release) (registry at) = Just (releasedFiber release)}
              (sym state) (releaseFound release))))

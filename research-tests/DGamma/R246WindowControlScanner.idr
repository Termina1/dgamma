module DGamma.R246WindowControlScanner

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
import DGamma.R246ControlScannerBilateral
import DGamma.R246WindowLinkedControl
import Decidable.Equality

%default total
%unbound_implicits off

||| On the real third window, authenticate the live stamps at the selected
||| reached control and its mapped original cut. The scanner runs on those
||| two actual prefixes; no scanner equation or target birth is supplied.
public export
0 r246WindowControlScanner :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (protocol : RegistrationProtocol key value world error) -> (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  {initial, sourceEnd, coreStart, cut, oldTailStart, originalEnd : SystemState name key value world error} ->
  {source : Transitions initial sourceEnd} -> {earlier : Transitions initial coreStart} -> {core : Transitions coreStart cut} ->
  {originalTail : Transitions oldTailStart originalEnd} -> {actor, root : name} -> {component : Component key value world error} ->
  (window : R245ThirdWindowCut name key world error value protocol nameEq keyEq source earlier core originalTail actor root component) ->
  ReplayInvariantBundle name key world error value protocol nameEq keyEq source ->
  UniqueRawNameInsertions name key world error value nameEq keyEq source ->
  (controlled : name) -> {action : Action name key value world error} -> O19LocalControl controlled action ->
  (hit : LocatedActionOccurrence action (swappedTrace (terminalResult (windowThirdNode window)))) ->
  (oldStamp : RegistrationGeneration name ** newStamp : RegistrationGeneration name **
    (lookupCurrentGeneration @{nameEq} controlled (scanFinalLive (scanGenerations nameEq Z [] (beforeActionOccurrence
      (replayActionOrigin (finiteDerivationOccurrenceCorrespondence (DPair.fst (r245ThirdWindowOperational window))) hit)))) = Just oldStamp,
     lookupCurrentGeneration @{nameEq} controlled (scanFinalLive (scanGenerations nameEq Z [] (beforeActionOccurrence hit))) = Just newStamp,
     generationForward (replayGenerationRenaming (finiteDerivationOccurrenceCorrespondence (DPair.fst (r245ThirdWindowOperational window)))) oldStamp = newStamp,
     generationBackward (replayGenerationRenaming (finiteDerivationOccurrenceCorrespondence (DPair.fst (r245ThirdWindowOperational window)))) newStamp = oldStamp))
r246WindowControlScanner protocol nameEq keyEq window bundle unique controlled control hit =
  r246ControlScannerBilateral protocol nameEq keyEq (DPair.fst (r245ThirdWindowOperational window)) bundle
    (swappedPremises (terminalResult (windowThirdNode window))) unique controlled hit
    (r246WindowLinkedControl protocol nameEq keyEq window bundle unique controlled control hit)

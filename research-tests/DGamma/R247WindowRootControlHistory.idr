module DGamma.R247WindowRootControlHistory

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP4DeletionGenerationScan
import DGamma.CP5ConfluenceCanonicalSortSpike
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
import DGamma.R246ReachedContinuation
import DGamma.R246ThirdContinuation
import DGamma.R246ThirdRootPosition
import DGamma.R247ControlPhase
import DGamma.R247ReachedRootLiveAtControl
import DGamma.R247WindowSuffixControlPhases
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

||| For a real post-window control of the same root, read back its reached
||| generation as the generation of the independently located native root
||| birth. Measure both cells and verify the actual retirement/removal
||| phase. This never equates the moved birth's source and target ordinals.
public export
0 r247WindowRootControlHistory :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (protocol : RegistrationProtocol key value world error) -> (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  {initial, sourceEnd, coreStart, cut, oldTailStart, originalEnd : SystemState name key value world error} ->
  {source : Transitions initial sourceEnd} -> {earlier : Transitions initial coreStart} -> {core : Transitions coreStart cut} ->
  {originalTail : Transitions oldTailStart originalEnd} -> {actor, root : name} -> {component : Component key value world error} ->
  (window : R245ThirdWindowCut name key world error value protocol nameEq keyEq source earlier core originalTail actor root component) ->
  ReplayInvariantBundle name key world error value protocol nameEq keyEq source ->
  UniqueRawNameInsertions name key world error value nameEq keyEq source ->
  {action : Action name key value world error} -> (control : O19LocalControl root action) ->
  (local : LocatedActionOccurrence action (continuationTape (r246ThirdContinuation (windowSecondSegments window) (windowThirdNode window)))) ->
  (birth : LocatedActionOccurrence (OInsert root Root component) (swappedTrace (terminalResult (windowThirdNode window))) **
    hit : LocatedActionOccurrence action (swappedTrace (terminalResult (windowThirdNode window))) **
    row : Fiber name key value world error **
    (locatedActionOrdinal birth = S (S (transitionCount (appendTransitions earlier core))),
     locatedActionOrdinal hit = S (S (S (transitionCount (appendTransitions earlier core)))) + locatedActionOrdinal local,
     lookupCurrentGeneration @{nameEq} root (scanFinalLive (scanGenerations nameEq Z [] (beforeActionOccurrence hit))) = Just (locatedRegistrationGeneration birth),
     LT (locatedActionOrdinal birth) (locatedActionOrdinal hit),
     R247ControlPhase nameEq control (actionBeforeState hit) (actionAfterState hit) (transitionTag (locatedTransition hit)) row))
r247WindowRootControlHistory {name} {key} {world} {error} {value} protocol nameEq keyEq {root} window bundle unique control local =
  case r247WindowSuffixControlPhases protocol nameEq keyEq window bundle unique root control local of
    (hit ** readback ** (controlOrdinal, _, phase)) => case r246ThirdRootPosition (windowSecondSegments window) (windowThirdNode window) of
      (birth ** birthOrdinal) => case r247ReachedRootLiveAtControl protocol nameEq keyEq
        (swappedPremises (terminalResult (windowThirdNode window)))
        (uniqueInsertionsAfterFiniteDerivation name key world error value protocol nameEq keyEq
          (DPair.fst (r245ThirdWindowOperational window)) unique) root birth hit
        (controlNewRow readback) (controlNewFound readback) (controlNewBirth readback) of
        (scanned, before) => (birth ** hit ** controlNewRow readback ** (birthOrdinal, controlOrdinal, scanned, before, phase))

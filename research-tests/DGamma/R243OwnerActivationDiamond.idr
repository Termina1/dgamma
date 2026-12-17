module DGamma.R243OwnerActivationDiamond

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.Metatheory
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5O19AdjacentReplayProducerSpike
import DGamma.R240RootActivationPair
import DGamma.R242Segments
import DGamma.R243OwnerBoundary
import Decidable.Equality

%default total
%unbound_implicits off

||| Restricted next owner-core branch. The terminal source edge must be
||| an owned paper activation; the neighbor Begin must check at its
||| ORIGINAL pre-terminal cut. Pair independence, alignment and registry
||| validity then come from the already reached run, not extra premises.
public export
0 r243OwnerActivationDiamond :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {protocol : RegistrationProtocol key value world error} ->
  {initial, coreStart, cut, oldTailStart, originalEnd, reachedEnd : SystemState name key value world error} ->
  {earlier : Transitions initial coreStart} -> {core : Transitions coreStart cut} ->
  {originalTail : Transitions oldTailStart originalEnd} -> {owner, actor, root : name} -> {component : Component key value world error} ->
  {reached : Transitions initial reachedEnd} ->
  (segments : R242ThreeSegments name key world error value nameEq keyEq
    (appendTransitions earlier core) originalTail actor root component reached) ->
  (boundary : R243OwnerBoundary name key world error value nameEq keyEq earlier core originalTail actor root component segments) ->
  ReplayInvariantBundle name key world error value protocol nameEq keyEq reached ->
  PaperActivationStep (ownerTerminal boundary) -> transitionActor (ownerTerminal boundary) = owner -> Not (actor = owner) ->
  {earlyEnd : SystemState name key value world error} ->
  (earlyChecked : checkedApplyAction @{nameEq} @{keyEq} (LBegin actor) (ownerTerminalBefore boundary) = Just (LBeginTag, earlyEnd)) ->
  LocalRelationalDiamond name key world error value nameEq keyEq (ownerTerminal boundary) (segmentOpening segments)
r243OwnerActivationDiamond {name} {key} {world} {error} {value} {nameEq} {keyEq} {earlier} {cut} {reachedEnd}
    {actor} {reached} segments boundary bundle terminalActivation terminalOwner distinct {earlyEnd} earlyChecked =
  activationActivationDiamondSpike nameEq keyEq (ownerTerminal boundary) (segmentOpening segments)
    (Fired {before = ownerTerminalBefore boundary} {afterState = earlyEnd} nameEq keyEq (LBegin actor) LBeginTag earlyChecked)
    (r240PairAligned reached (appendTransitions earlier (ownerBeforeLast boundary))
      (ownerTerminal boundary) (segmentOpening segments) suffix (ownerNeighborAdjacent boundary) bundle)
    (AlignedStep (LBegin actor) LBeginTag earlyChecked NoTransitions AlignedEnd)
    (sym (segmentOpeningAction segments)) (sym (segmentOpeningTag segments)) terminalActivation
    (PaperBeginStep (segmentOpeningAction segments) (segmentOpeningTag segments))
    (\same => distinct (trans (sym (trans (o19TransitionActorOwner (segmentOpening segments))
      (cong actionOwner (segmentOpeningAction segments)))) (trans (sym same) terminalOwner)))
    validCut (r240PairIndependent reached (appendTransitions earlier (ownerBeforeLast boundary))
      (ownerTerminal boundary) (segmentOpening segments) suffix (ownerNeighborAdjacent boundary) bundle)
  where
    0 suffix : Transitions (segmentOpeningEnd segments) reachedEnd
    suffix = MoreTransitions (segmentFinishing segments) (MoreTransitions (segmentRoot segments) (segmentSuffix segments))

    0 validCut : registryWellFormed @{nameEq} @{keyEq} (ownerTerminalBefore boundary) = True
    validCut = alignedTraceWellFormedEnd nameEq keyEq (appendTransitions earlier (ownerBeforeLast boundary))
      (Builtin.fst (alignedAppendSplit (appendTransitions earlier (ownerBeforeLast boundary))
        (MoreTransitions (ownerTerminal boundary) (MoreTransitions (segmentOpening segments) suffix))
        (replace {p = AlignedTransitions name key world error value nameEq keyEq}
          (sym (ownerNeighborAdjacent boundary)) (replayAligned bundle)))) (replayInitialWellFormed bundle)

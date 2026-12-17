module DGamma.CP5L3R24RetainedRemovePacket

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5GeneratedOrchestrationMatched
import DGamma.CP5L3R22ExtendLiveScan
import DGamma.CP5L3R22ReadLivePrefix
import DGamma.CP5L3R22RetainedCut
import DGamma.CP5L3R23FirstStampedRemove
import DGamma.CP5L3R24FirstRemoveOrdinal
import DGamma.CP5L3R24FreshGeneratedHead
import DGamma.CP5L3R24LocateStampedRemoval
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| Reify R23's retained-peer removal arm, starting with the actual fresh
||| generated cell at the accepted insertion, not with inferred endpoint data.
public export
0 l3r24RetainedRemovePacket :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {initial, finalState : SystemState name key value world error} ->
  {whole : Transitions initial finalState} ->
  {event : RegistrationEvent name key world error value} ->
  AlignedTransitions name key world error value nameEq keyEq whole ->
  (cut : L3R22RetainedCut nameEq whole event) ->
  (removed : L3R23FirstStampedRemove nameEq (eventChild event) (eventChildGeneration event)
    (S (birthOrdinal cut))
    (advanceGenerationEnvironment @{nameEq} (birthOrdinal cut) (transitionAction (birthEdge cut))
      (indexedLiveGenerations (birthIndex cut))) (postBirthTape cut)) ->
  (packet : LocatedGeneratedOrchestration name key world error value nameEq whole **
    (generatedRemoval packet = True, generatedCurrent packet = eventChildGeneration event,
     generatedActor packet = eventChild event, generatedParent packet = eventParent event,
     locatedActionOrdinal (generatedOccurrence packet) = l3r24FirstRemoveOrdinal removed))
l3r24RetainedRemovePacket {name} {key} {world} {error} {value} {nameEq} {keyEq} {event} aligned cut removed =
  case l3r22ReadLivePrefix (retainedPrefix cut) of
    (prior ** (split, count, scanned)) =>
      case l3r22ExtendLiveScan prior scanned (birthEdge cut) (postBirthTape cut) of
        (extended ** (appended, longer, afterScan)) =>
          l3r24LocateStampedRemoval (eventChild event) (eventParent event) (eventChildGeneration event)
            aligned extended (trans appended split) (trans longer (cong S count)) afterScan
            (freshFiber (eventComponent event) (ChildOf (eventParent event)))
            (l3r24FreshGeneratedHead (eventChild event) (eventParent event) (eventComponent event)
              (snd (alignedAppendSplit prior (MoreTransitions (birthEdge cut) (postBirthTape cut))
                (replace {p = AlignedTransitions name key world error value nameEq keyEq} (sym split) aligned)))
              (birthAction cut)) Refl removed

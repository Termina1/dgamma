module DGamma.CP5L3R8PlacedRetirementPacket

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5CurrentGenerationBirthSpike
import DGamma.CP5GeneratedOrchestrationMatched
import DGamma.CP5GeneratedRetirementTransportSpike
import DGamma.CP5RetirementHistorySpike
import DGamma.CP5UniqueRawNameInsertions
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| Authenticate the actual retirement at its specified site in the A9
||| occurrence domain, retaining the physical position through the join.
export
0 l3r8PlacedRetirementPacket :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  {initial, finalState : SystemState name key value world error} ->
  (tape : Transitions initial finalState) ->
  (0 aligned : AlignedTransitions name key world error value nameEq keyEq tape) ->
  (0 empty : bindings (registry initial) = []) ->
  (0 unique : UniqueRawNameInsertions name key world error value nameEq keyEq tape) ->
  (child, parent : name) -> (finalFiber : Fiber name key value world error) ->
  (0 found : lookupFiber @{nameEq} child (registry finalState) = Just finalFiber) ->
  (0 owned : fiberParent finalFiber = ChildOf parent) ->
  (retirement : LocatedActionOccurrence (ORetire child) tape) ->
  (packet : LocatedGeneratedOrchestration name key world error value nameEq tape **
    (generatedActor packet = child, generatedRemoval packet = False,
     locatedActionOrdinal (generatedOccurrence packet) = locatedActionOrdinal retirement))
l3r8PlacedRetirementPacket {name} {key} {world} {error} {value}
  nameEq keyEq tape aligned empty unique child parent finalFiber found owned retirement =
  case retirementLocatedSource name key world error value nameEq keyEq tape aligned child retirement of
    (sourceFiber ** sourceFound) => case generatedCompletePrefixScan name key world error value nameEq Z []
      (beforeActionOccurrence retirement) of
      (ordinal ** live ** scan) =>
        case currentDomainFromEmptyScan name key world error value nameEq keyEq (beforeActionOccurrence retirement)
          ordinal live scan
          (fst (alignedAppendSplit (beforeActionOccurrence retirement)
            (MoreTransitions (locatedTransition retirement) (afterActionOccurrence retirement))
            (replace {p = AlignedTransitions name key world error value nameEq keyEq}
              (sym (actionOccurrenceDecomposition retirement)) aligned))) empty child sourceFiber sourceFound of
          (generation ** current) =>
            (MkLocatedGeneratedOrchestration child False retirement sourceFiber parent sourceFound
              (trans (cong fst (actualPrefixEndpointMetadata name key world error value nameEq keyEq tape
                (beforeActionOccurrence retirement) (MoreTransitions (locatedTransition retirement) (afterActionOccurrence retirement))
                (actionOccurrenceDecomposition retirement) aligned empty unique child sourceFiber finalFiber sourceFound found)) owned)
              ordinal live scan generation current ** (Refl, Refl, Refl))

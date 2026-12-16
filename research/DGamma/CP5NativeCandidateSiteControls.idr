module DGamma.CP5NativeCandidateSiteControls

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5CurrentGenerationBirthSpike
import DGamma.CP5GeneratedOrchestrationPaired
import DGamma.CP5GeneratedRetirementTransportSpike
import DGamma.CP5ImmutableBirthMetadataSpike
import DGamma.CP5L3R11ScanNativeGenerations
import DGamma.CP5NativeCandidateSiteMap
import DGamma.CP5R216OriginalRelease
import DGamma.CP5RetirementHistorySpike
import DGamma.CP5UniqueRawNameInsertions
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

private
0 controlSource :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> {initial, end : SystemState name key value world error} ->
  (tape : Transitions initial end) -> AlignedTransitions name key world error value ne ke tape ->
  (kind : Bool) -> (actor : name) ->
  (hit : LocatedActionOccurrence (generatedOrchestrationAction name key world error value kind actor) tape) ->
  (cell : Fiber name key value world error ** lookupFiber @{ne} actor (registry (actionBeforeState hit)) = Just cell)
controlSource {name} {key} {world} {error} {value} ne ke tape aligned kind actor hit =
  see (lookupFiber @{ne} actor (registry (actionBeforeState hit))) Refl
  where
    0 noneFails : (removal : Bool) -> lookupFiber {name} {key} {world} {error} {value} @{ne} actor (registry (actionBeforeState hit)) = Nothing ->
      applyAction @{ne} @{ke} (generatedOrchestrationAction name key world error value removal actor) (actionBeforeState hit) = Nothing
    noneFails False none = rewrite none in Refl
    noneFails True none = rewrite none in Refl

    0 see : (found : Maybe (Fiber name key value world error)) -> lookupFiber @{ne} actor (registry (actionBeforeState hit)) = found ->
      (cell : Fiber name key value world error ** lookupFiber @{ne} actor (registry (actionBeforeState hit)) = Just cell)
    see Nothing none = void (nothingIsNotJust (trans (sym (noneFails kind none))
      (retirementAlignedLocatedRaw name key world error value ne ke tape aligned _ hit)))
    see (Just cell) found = (cell ** found)

private
0 packetAtChildControl :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> {initial, end : SystemState name key value world error} ->
  (tape : Transitions initial end) -> AlignedTransitions name key world error value ne ke tape -> bindings (registry initial) = [] ->
  (kind : Bool) -> (actor, parent : name) -> (cell : Fiber name key value world error) ->
  (hit : LocatedActionOccurrence (generatedOrchestrationAction name key world error value kind actor) tape) ->
  lookupFiber @{ne} actor (registry (actionBeforeState hit)) = Just cell -> fiberParent cell = ChildOf parent ->
  (packet : LocatedGeneratedOrchestration name key world error value ne tape **
    (generatedRemoval packet = kind, generatedActor packet = actor, locatedActionOrdinal (generatedOccurrence packet) = locatedActionOrdinal hit))
packetAtChildControl {name} {key} {world} {error} {value} ne ke tape aligned empty kind actor parent cell hit found role =
  case l3r11ScanNativeGenerations ne 0 [] (beforeActionOccurrence hit) of
    (site ** live ** scanned) => case currentDomainFromEmptyScan name key world error value ne ke (beforeActionOccurrence hit)
        site live scanned (alignedBeforePhysicalHit hit aligned) empty actor cell found of
      (stamp ** exact) => (MkLocatedGeneratedOrchestration actor kind hit cell parent found role site live scanned stamp exact ** (Refl, Refl, Refl))

private
0 generatedActionStamp : {name, key, world, error : Type} -> {value : key -> Type} ->
  {initial, end : SystemState name key value world error} -> {tape : Transitions initial end} ->
  {actor, parent : name} -> {component : Component key value world error} ->
  (birth : LocatedGeneratedRegistration actor parent component tape) ->
  locatedRegistrationGeneration (generatedRegistrationActionOccurrence birth) = registrationGeneration birth
generatedActionStamp (MkLocatedGeneratedRegistration _ _ _ _ _ _ _) = Refl

private
0 candidateControlAtPeer :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> {initial, endL, endR : SystemState name key value world error} ->
  (left : Transitions initial endL) -> (right : Transitions initial endR) ->
  AlignedTransitions name key world error value ne ke left -> AlignedTransitions name key world error value ne ke right ->
  bindings (registry initial) = [] ->
  UniqueRawNameInsertions name key world error value ne ke left -> UniqueRawNameInsertions name key world error value ne ke right ->
  (move : Nat -> Nat) ->
  ({act : Action name key value world error} -> (source : LocatedActionOccurrence act left) ->
    (target : LocatedActionOccurrence act right ** move (locatedActionOrdinal source) = locatedActionOrdinal target)) ->
  (source : LocatedGeneratedOrchestration name key world error value ne left) ->
  (target : LocatedGeneratedOrchestration name key world error value ne right **
    (generatedRemoval target = generatedRemoval source,
     moveBirthOrdinal move (generatedCurrent source) = generatedCurrent target,
     move (locatedActionOrdinal (generatedOccurrence source)) = locatedActionOrdinal (generatedOccurrence target)))
candidateControlAtPeer {name} {key} {world} {error} {value} ne ke left right alignedL alignedR empty uniqueL uniqueR move find source =
  case find (generatedOccurrence source) of
    (hit ** atPeer) => case controlSource ne ke right alignedR (generatedRemoval source) (generatedActor source) hit of
      (cell ** found) => case generatedControlBirth ne ke left alignedL empty uniqueL source of
        (birth ** stamped) => case find (generatedRegistrationActionOccurrence birth) of
          (targetBirth ** targetAt) => pack hit atPeer cell found targetBirth
            (trans (cong (moveBirthOrdinal move) (sym (trans (generatedActionStamp birth) stamped)))
              (cong (MkRegistrationGeneration (generatedActor source)) targetAt))
  where
    0 pack : (hit : LocatedActionOccurrence (generatedOrchestrationAction name key world error value
        (generatedRemoval source) (generatedActor source)) right) ->
      move (locatedActionOrdinal (generatedOccurrence source)) = locatedActionOrdinal hit ->
      (cell : Fiber name key value world error) -> lookupFiber @{ne} (generatedActor source) (registry (actionBeforeState hit)) = Just cell ->
      (born : LocatedActionOccurrence (OInsert (generatedActor source) (ChildOf (generatedParent source))
        (fiberComponent (generatedFiber source))) right) ->
      moveBirthOrdinal move (generatedCurrent source) = locatedRegistrationGeneration born ->
      (target : LocatedGeneratedOrchestration name key world error value ne right **
        (generatedRemoval target = generatedRemoval source,
         moveBirthOrdinal move (generatedCurrent source) = generatedCurrent target,
         move (locatedActionOrdinal (generatedOccurrence source)) = locatedActionOrdinal (generatedOccurrence target)))
    pack hit atPeer cell found born mapped =
      case uniqueRawBirthMetadata name key world error value ne ke right uniqueR (generatedActor source)
          (fiberParent cell) (ChildOf (generatedParent source)) (fiberComponent cell) (fiberComponent (generatedFiber source))
          (rawMetadataBirthAtPrefix name key world error value ne ke right (beforeActionOccurrence hit)
            (MoreTransitions (locatedTransition hit) (afterActionOccurrence hit)) (actionOccurrenceDecomposition hit)
            (alignedBeforePhysicalHit hit alignedR) empty (generatedActor source) cell found) born of
        metadata => case packetAtChildControl ne ke right alignedR empty (generatedRemoval source) (generatedActor source)
            (generatedParent source) cell hit found (cong fst metadata) of
          (target ** (kind, actor, targetAt)) => (target ** (kind,
            trans mapped (sym (generatedPacketMatchesCurrentBirth name key world error value ne ke right uniqueR target
              (generatedActor source) actor (locatedRegistrationGeneration born)
              (MkCurrentGenerationBirth (ChildOf (generatedParent source)) (fiberComponent (generatedFiber source)) born Refl))),
            trans atPeer (sym targetAt)))

||| The literal ID permutation itself induces order-free A9. A matched
||| control's scope is authenticated at its own cut; the actual current
||| stamp is the unique birth at the mapped physical ordinal.
export
0 candidateGeneratedPairedFromSites :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> {initial, endL, endR : SystemState name key value world error} ->
  (left : Transitions initial endL) -> (right : Transitions initial endR) ->
  AlignedTransitions name key world error value ne ke left -> AlignedTransitions name key world error value ne ke right ->
  bindings (registry initial) = [] ->
  UniqueRawNameInsertions name key world error value ne ke left -> UniqueRawNameInsertions name key world error value ne ke right ->
  (sites : LiteralSiteReplay left right) ->
  GeneratedOrchestrationPaired name key world error value ne left right (generationThroughSites (literalSiteMap sites))
candidateGeneratedPairedFromSites {name} {key} {world} {error} {value} ne ke left right alignedL alignedR empty uniqueL uniqueR sites =
  MkGeneratedOrchestrationPaired (\event => fst (forward event)) (\event => fst (backward event))
    (\event => fst (snd (forward event))) (\event => fst (snd (snd (forward event))))
    (\event => fst (snd (backward event))) (\event => fst (snd (snd (backward event))))
    (\event => trans (sym (snd (snd (snd (backward (fst (forward event)))))))
      (trans (cong (renameBackward (literalSiteMap sites)) (sym (snd (snd (snd (forward event))))))
        (renameLeftInverse (literalSiteMap sites) (locatedActionOrdinal (generatedOccurrence event)))))
    (\event => trans (sym (snd (snd (snd (forward (fst (backward event)))))))
      (trans (cong (renameForward (literalSiteMap sites)) (sym (snd (snd (snd (backward event))))))
        (renameRightInverse (literalSiteMap sites) (locatedActionOrdinal (generatedOccurrence event)))))
  where
    0 forward : (source : LocatedGeneratedOrchestration name key world error value ne left) ->
      (target : LocatedGeneratedOrchestration name key world error value ne right **
        (generatedRemoval target = generatedRemoval source,
         moveBirthOrdinal (renameForward (literalSiteMap sites)) (generatedCurrent source) = generatedCurrent target,
         renameForward (literalSiteMap sites) (locatedActionOrdinal (generatedOccurrence source)) = locatedActionOrdinal (generatedOccurrence target)))
    forward = candidateControlAtPeer ne ke left right alignedL alignedR empty uniqueL uniqueR (renameForward (literalSiteMap sites)) (locatedPeer sites)

    0 backward : (target : LocatedGeneratedOrchestration name key world error value ne right) ->
      (source : LocatedGeneratedOrchestration name key world error value ne left **
        (generatedRemoval source = generatedRemoval target,
         moveBirthOrdinal (renameBackward (literalSiteMap sites)) (generatedCurrent target) = generatedCurrent source,
         renameBackward (literalSiteMap sites) (locatedActionOrdinal (generatedOccurrence target)) = locatedActionOrdinal (generatedOccurrence source)))
    backward = candidateControlAtPeer ne ke right left alignedR alignedL empty uniqueR uniqueL (renameBackward (literalSiteMap sites)) (locatedPeerBack sites)

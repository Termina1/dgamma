module DGamma.CP5CanonicalIndependentNames

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5CanonicalClassAlphabet
import DGamma.CP5CanonicalCompleteProjection
import DGamma.CP5CanonicalIndependentInventory
import DGamma.CP5ConfluenceDeletionChainSpike
import DGamma.CP5O20ChronologyPairingSpike
import DGamma.CP5CanonicalIndependentCells
import DGamma.CP5CanonicalLogicalSites
import DGamma.CP5CanonicalOccurrenceRoster
import DGamma.CP5CanonicalPhysicalClasses
import DGamma.CP5CanonicalRetainedInputs
import DGamma.CP5CanonicalReverseInputs
import DGamma.CP5CanonicalRootProjection
import DGamma.CP5CanonicalStableBirth
import DGamma.CP5CanonicalStableRenaming
import DGamma.CP5CanonicalStableSlots
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5CurrentGenerationBirthSpike
import DGamma.CP5ImmutableBirthMetadataSpike
import DGamma.CP5NativeEpisodeAlignment
import DGamma.CP5R216OriginalRelease
import DGamma.CP5RootOrchestrationTransportSpike
import DGamma.Metatheory
import Data.List.Elem
import Decidable.Equality

%default total
%unbound_implicits off

private
0 prependRootLocated : {name, key, world, error : Type} -> {value : key -> Type} -> {ne : DecEq name} ->
  {initial, middle, final : SystemState name key value world error} -> (step : Transition initial middle) ->
  (rest : Transitions middle final) -> {action : Action name key value world error} ->
  (hit : LocatedActionOccurrence action rest ** RootOrchestrationStep ne (locatedTransition hit)) ->
  (hit : LocatedActionOccurrence action (MoreTransitions step rest) ** RootOrchestrationStep ne (locatedTransition hit))
prependRootLocated {name} {key} {world} {error} {value} step rest {action} (MkLocatedActionOccurrence before afterState pre edge post exact split ** root) =
  (MkLocatedActionOccurrence before afterState (MoreTransitions step pre) edge post exact (cong (MoreTransitions step) split) ** root)

private
0 projectedRootLocated : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> {initial, final : SystemState name key value world error} -> (trace : Transitions initial final) ->
  {action : Action name key value world error} -> Elem action (rootProjection ne trace) ->
  (hit : LocatedActionOccurrence action trace ** RootOrchestrationStep ne (locatedTransition hit))
projectedRootLocated ne NoTransitions absent = void (uninhabited absent)
projectedRootLocated ne (MoreTransitions {first} step rest) member with (rootCommand ne first (transitionAction step)) proof rootFlag
  projectedRootLocated ne (MoreTransitions step rest) Here | True =
    (MkLocatedActionOccurrence _ _ NoTransitions step rest Refl Refl ** rootStepFromFlag ne step rootFlag)
  projectedRootLocated ne (MoreTransitions step rest) (There later) | True = prependRootLocated step rest (projectedRootLocated ne rest later)
  projectedRootLocated ne (MoreTransitions step rest) member | False = prependRootLocated step rest (projectedRootLocated ne rest member)

||| The one historical tape map is the identity on the complete literal
||| root command word, even on retire/remove of roots absent at the endpoint.
export
0 stableTapeKeepsRootCommand : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (protocol : RegistrationProtocol key value world error) ->
  {initial, finalL, finalR : SystemState name key value world error} ->
  (left : Transitions initial finalL) -> {right : Transitions initial finalR} ->
  (inputs : SameOrchestrationModuloGenerated ne ke left right) -> (cap : NativeEpisodeInputs protocol inputs) ->
  (roster : CommonGuardRoster inputs) -> (tapeMap : StableTapeRenaming inputs (retainedBirthChronologies (orchestrationSlots roster))) ->
  {action : Action name key value world error} -> Elem action (rootProjection ne left) ->
  renamedGuardAction (tapeNameBijection tapeMap) action = action
stableTapeKeepsRootCommand {name} {key} {world} {error} {value} ne ke protocol left inputs cap roster tapeMap {action} rootInput =
  case projectedRootLocated ne left rootInput of
    (hit ** auth) => keep hit auth
  where
    0 fixedBirth : {owner : name} -> {component : Component key value world error} ->
      (birth : LocatedActionOccurrence (OInsert owner Root component) left) -> renameForward (tapeNameBijection tapeMap) owner = owner
    fixedBirth {owner} birth = stableTapeKeepsLiteralRoot tapeMap (MkRegistrationGeneration owner (locatedActionOrdinal birth)) (rootBirthAnchorComplete 0 birth)

    0 residentRoot : (hit : LocatedActionOccurrence action left) -> (owner : name) ->
      (fiber : Fiber name key value world error) -> lookupFiber @{ne} owner (registry (actionBeforeState hit)) = Just fiber ->
      fiberParent fiber = Root -> renameForward (tapeNameBijection tapeMap) owner = owner
    residentRoot hit owner fiber found parent = fixedBirth (replace {p = \scope => LocatedActionOccurrence (OInsert owner scope (fiberComponent fiber)) left}
      parent (rawMetadataBirthAtPrefix name key world error value ne ke left (beforeActionOccurrence hit)
        (MoreTransitions (locatedTransition hit) (afterActionOccurrence hit)) (actionOccurrenceDecomposition hit)
        (alignedBeforePhysicalHit hit (replayAligned (nativeLeftReplay cap))) (replayInitialEmpty (nativeLeftReplay cap)) owner fiber found))

    0 keep : (hit : LocatedActionOccurrence action left) -> RootOrchestrationStep ne (locatedTransition hit) ->
      renamedGuardAction (tapeNameBijection tapeMap) action = action
    keep hit (RootInsertStep label) = finish (trans (sym (locatedAction hit)) label)
      where
        0 finish : {owner : name} -> {component : Component key value world error} -> action = OInsert owner Root component ->
          renamedGuardAction (tapeNameBijection tapeMap) action = action
        finish {owner} {component} same = replace {p = \label => renamedGuardAction (tapeNameBijection tapeMap) label = label} (sym same)
          (cong (\n => OInsert n Root component) (fixedBirth (replace {p = \a => LocatedActionOccurrence a left} same hit)))
    keep hit (RootRetireStep {n} fiber found parent label) =
      replace {p = \label => renamedGuardAction (tapeNameBijection tapeMap) label = label} (trans (sym label) (locatedAction hit))
        (cong ORetire (residentRoot hit n fiber found parent))
    keep hit (RootRemoveStep {n} fiber found parent label) =
      replace {p = \label => renamedGuardAction (tapeNameBijection tapeMap) label = label} (trans (sym label) (locatedAction hit))
        (cong ORemove (residentRoot hit n fiber found parent))

||| Upgrade class-aware matching to one ordinary Lemma-56 action map. The
||| class comparison kept roots literal; the same historical bijection is
||| proved to fix those literal names as well.
export
0 logicalPeerRenamesLabel : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (protocol : RegistrationProtocol key value world error) ->
  {initial, finalL, finalR : SystemState name key value world error} ->
  (left : Transitions initial finalL) -> {right : Transitions initial finalR} ->
  (inputs : SameOrchestrationModuloGenerated ne ke left right) -> (cap : NativeEpisodeInputs protocol inputs) ->
  (rosterL : CommonGuardRoster (reverseOrchestrationInputs inputs)) -> (rosterR : CommonGuardRoster inputs) ->
  (tapeMap : StableTapeRenaming inputs (retainedBirthChronologies (orchestrationSlots rosterR))) ->
  {i : Nat} -> {row : GuardSlot name key world error value} -> {at : WordSite i (commonGuardSlots ne rosterL) row} ->
  (peer : LogicalSlotPeer ne (tapeNameBijection tapeMap) (commonGuardSlots ne rosterL) (commonGuardSlots ne rosterR) i row at) ->
  renamedGuardAction (tapeNameBijection tapeMap) (slotAction row) = slotAction (peerSlot peer)
logicalPeerRenamesLabel {name} {key} {world} {error} {value} ne ke protocol left inputs cap rosterL rosterR tapeMap {row} {at} peer =
  trans (asShape row (nativeRosterShape ne rosterL (siteInWord at))) (peerLabel peer)
  where
    0 asShape : (row : GuardSlot name key world error value) -> NativeRosterShape (rootProjection ne left) (slotRole row) (slotAction row) ->
      renamedGuardAction (tapeNameBijection tapeMap) (slotAction row) =
        renamedInputLabel (tapeNameBijection tapeMap) (classifySlot row) (slotAction row)
    asShape (MkGuardSlot RootInputSlot rank action) (NativeRootSlot member) =
      stableTapeKeepsRootCommand ne ke protocol left inputs cap rosterR tapeMap member
    asShape (MkGuardSlot GeneratedControlSlot rank (ORetire _)) NativeRetireSlot = Refl
    asShape (MkGuardSlot GeneratedControlSlot rank (ORemove _)) NativeRemoveSlot = Refl
    asShape (MkGuardSlot (RegistrationSlot _ _) rank (OInsert _ (ChildOf _) _)) NativeBirthSlot = Refl
    asShape (MkGuardSlot (ActivationSlot _) rank (LBegin _)) NativeBeginSlot = Refl
    asShape (MkGuardSlot (ActivationSlot _) rank (LAdvance _)) NativeAdvanceSlot = Refl

public export
record MatchedRosterBirths {name, key, world, error : Type} {value : key -> Type}
  {ne : DecEq name} {ke : DecEq key} {initial, finalL, finalR : SystemState name key value world error}
  {left : Transitions initial finalL} {right : Transitions initial finalR}
  {inputs : SameOrchestrationModuloGenerated ne ke left right}
  (roster : CommonGuardRoster inputs) (atL, atR : GuardSlot name key world error value)
  (parentL, parentR : name) (siteL, siteR : Nat) where
  constructor MkMatchedRosterBirths
  leftBirthCell : RegistrationEvent name key world error value
  rightBirthCell : RegistrationEvent name key world error value
  0 leftBirthMember : Elem leftBirthCell (leftChronology (retainedBirthChronologies (orchestrationSlots roster)))
  0 rightBirthMember : Elem rightBirthCell (rightChronology (retainedBirthChronologies (orchestrationSlots roster)))
  0 leftBirthParent : eventParent leftBirthCell = parentL
  0 rightBirthParent : eventParent rightBirthCell = parentR
  0 leftBirthSite : generationBirthOrdinal (eventChildGeneration leftBirthCell) = siteL
  0 rightBirthSite : generationBirthOrdinal (eventChildGeneration rightBirthCell) = siteR
  0 leftBirthLabel : slotAction atL = OInsert (eventChild leftBirthCell) (ChildOf (eventParent leftBirthCell)) (eventComponent leftBirthCell)
  0 rightBirthLabel : slotAction atR = OInsert (eventChild rightBirthCell) (ChildOf (eventParent rightBirthCell)) (eventComponent rightBirthCell)
  0 birthCellMatch : RegistrationEventMatch (generatedGenerationBijection inputs) leftBirthCell rightBirthCell

||| A corresponding birth cell is the authenticated registration-tree row,
||| not merely an equal literal label at some other child site.
export
0 pairedRosterBirths : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (protocol : RegistrationProtocol key value world error) ->
  {initial, finalL, finalR : SystemState name key value world error} ->
  (left : Transitions initial finalL) -> (right : Transitions initial finalR) ->
  (inputs : SameOrchestrationModuloGenerated ne ke left right) -> (cap : NativeEpisodeInputs protocol inputs) ->
  (rosterL : CommonGuardRoster (reverseOrchestrationInputs inputs)) -> (rosterR : CommonGuardRoster inputs) ->
  (redL : ClosingFreeReduction name key world error value protocol ne ke left) ->
  (redR : ClosingFreeReduction name key world error value protocol ne ke right) ->
  (tapeMap : StableTapeRenaming inputs (retainedBirthChronologies (orchestrationSlots rosterR))) ->
  {atL, atR : GuardSlot name key world error value} -> Elem atL (commonGuardSlots ne rosterL) -> Elem atR (commonGuardSlots ne rosterR) ->
  renamedGuardAction (tapeNameBijection tapeMap) (slotAction atL) = slotAction atR ->
  (parentL, parentR : name) -> (siteL, siteR : Nat) -> slotRole atL = RegistrationSlot parentL siteL -> slotRole atR = RegistrationSlot parentR siteR ->
  MatchedRosterBirths rosterR atL atR parentL parentR siteL siteR
pairedRosterBirths {name} {key} {world} {error} {value} ne ke protocol left right inputs cap rosterL rosterR redL redR tapeMap
    {atL} {atR} inL inR renames parentL parentR siteL siteR roleL roleR =
  case commonGuardBirthEvent ne rosterL inL parentL siteL roleL of
    (evL ** (memberL, ownerL, ordinalL, labelL)) => case commonGuardBirthEvent ne rosterR inR parentR siteR roleR of
      (evR ** (memberR, ownerR, ordinalR, labelR)) => MkMatchedRosterBirths evL evR (realLeft evL memberL) memberR
        ownerL ownerR ordinalL ordinalR labelL labelR (match evL evR (realLeft evL memberL) memberR labelL labelR)
  where
    0 commonBirths : O20PairedNativeChronologies name key world error value ne (generatedGenerationBijection inputs) left right
      (leftFinalIndex (generatedRegistrationTree inputs)) (rightFinalIndex (generatedRegistrationTree inputs))
    commonBirths = retainedBirthChronologies (orchestrationSlots rosterR)

    0 realLeft : (event : RegistrationEvent name key world error value) ->
      Elem event (rightChronology (retainedBirthChronologies (orchestrationSlots rosterL))) -> Elem event (leftChronology commonBirths)
    realLeft event at = replace {p = Elem event}
      (nativeActivationScanWordUnique (rightChronologyScan (retainedBirthChronologies (orchestrationSlots rosterL))) (leftChronologyScan commonBirths)) at

    0 match : (evL, evR : RegistrationEvent name key world error value) ->
      Elem evL (leftChronology commonBirths) -> Elem evR (rightChronology commonBirths) ->
      slotAction atL = OInsert (eventChild evL) (ChildOf (eventParent evL)) (eventComponent evL) ->
      slotAction atR = OInsert (eventChild evR) (ChildOf (eventParent evR)) (eventComponent evR) ->
      RegistrationEventMatch (generatedGenerationBijection inputs) evL evR
    match evL evR memberL memberR labelL labelR = case o20ChronologyLeftCovered (chronologyPairing commonBirths) evL memberL of
      (realR ** (actual, paired)) => replace {p = RegistrationEventMatch (generatedGenerationBijection inputs) evL}
        (sameNamedRetainedEvent (rightChronologyScan commonBirths) (nativeRightUnique cap) realR evR actual memberR (ownerId realR paired actual)) paired
      where
        0 ownerId : (realR : RegistrationEvent name key world error value) -> RegistrationEventMatch (generatedGenerationBijection inputs) evL realR ->
          Elem realR (rightChronology commonBirths) -> eventChild realR = eventChild evR
        ownerId realR paired actual = cong actionOwner (trans (sym (stableRenamedRetainedInsert ne ke protocol left right inputs commonBirths
          (MkCanonicalizationPremises (nativeLeftReplay cap)) (MkCanonicalizationPremises (nativeRightReplay cap))
          (nativeLeftUnique cap) (nativeRightUnique cap) redL redR tapeMap evL realR memberL actual paired))
          (trans (cong (renamedGuardAction (tapeNameBijection tapeMap)) (sym labelL)) (trans renames labelR)))

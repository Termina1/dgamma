module DGamma.CP5CanonicalBilateralClassReadback

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5CanonicalEpisodeRoster
import DGamma.CP5CanonicalClassAlphabet
import DGamma.CP5CanonicalControlSites
import DGamma.CP5CanonicalInterleavingDecode
import DGamma.CP5CanonicalPairedMultiplicity
import DGamma.CP5CanonicalPhysicalClasses
import DGamma.CP5CanonicalReducedClasses
import DGamma.CP5CanonicalRetainedInputs
import DGamma.CP5CanonicalRootProjection
import DGamma.CP5CanonicalStableRenaming
import DGamma.CP5CanonicalStableScope
import DGamma.CP5ConfluenceDeletionChainSpike
import DGamma.CP5ConfluenceRenamingCompositionSpike
import DGamma.CP5CurrentGenerationBirthSpike
import DGamma.CP5ImmutableBirthMetadataSpike
import DGamma.CP5CanonicalReducedRoster
import DGamma.CP5L3R47ActiveAtLookup
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5GeneratedOrchestrationPaired
import DGamma.CP5L3R13ControlRoster
import DGamma.CP5L3R65ActiveRow
import DGamma.CP5O20ChronologyPairingSpike
import DGamma.CP5O20GlobalActivationHistorySpike
import DGamma.CP5UniqueRawNameInsertions
import Data.List
import Data.List.Elem
import Decidable.Equality

%default total
%unbound_implicits off

public export
0 nativeClassLabels : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (class : DecodeClass name) -> {initial, final : SystemState name key value world error} ->
  Transitions initial final -> List (Action name key value world error)
nativeClassLabels ne class trace = map snd (classWord (classEquality @{ne}) fst class (classedNativeWord ne trace))

||| Independent reduction witnesses have the same literal root word, not
||| only the same collection of root participants.
export
0 bilateralReducedRootWord : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> {ke : DecEq key} -> {protocol : RegistrationProtocol key value world error} ->
  {initial, finalL, finalR : SystemState name key value world error} ->
  {left : Transitions initial finalL} -> {right : Transitions initial finalR} ->
  SameOrchestrationModuloGenerated ne ke left right ->
  (reductionL : ClosingFreeReduction name key world error value protocol ne ke left) ->
  (reductionR : ClosingFreeReduction name key world error value protocol ne ke right) ->
  nativeClassLabels ne rootClass (reducedTrace reductionL) = nativeClassLabels ne rootClass (reducedTrace reductionR)
bilateralReducedRootWord ne {left} {right} inputs reductionL reductionR =
  trans (cong (map snd) (reducedRootClassWord ne reductionL))
    (trans (cong (map snd . map (rootClass,)) (matchedRootProjection (sameExternalInputs inputs)))
      (sym (cong (map snd) (reducedRootClassWord ne reductionR))))

||| Complete native generated birth classes are literal matched component
||| labels after the retained finite extension, regardless of site order.
export
0 bilateralReducedBirthWord : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (protocol : RegistrationProtocol key value world error) ->
  {initial, finalL, finalR : SystemState name key value world error} ->
  (left : Transitions initial finalL) -> (right : Transitions initial finalR) ->
  (inputs : SameOrchestrationModuloGenerated ne ke left right) ->
  (births : O20PairedNativeChronologies name key world error value ne (generatedGenerationBijection inputs) left right
    (leftFinalIndex (generatedRegistrationTree inputs)) (rightFinalIndex (generatedRegistrationTree inputs))) ->
  (premisesL : CanonicalizationPremises name key world error value protocol ne ke left) ->
  (premisesR : CanonicalizationPremises name key world error value protocol ne ke right) ->
  UniqueRawNameInsertions name key world error value ne ke left ->
  UniqueRawNameInsertions name key world error value ne ke right ->
  (reductionL : ClosingFreeReduction name key world error value protocol ne ke left) ->
  (reductionR : ClosingFreeReduction name key world error value protocol ne ke right) ->
  (map : StableTapeRenaming inputs births) -> (source, target : RegistrationEvent name key world error value) ->
  Elem source (leftChronology births) -> Elem target (rightChronology births) ->
  RegistrationEventMatch (generatedGenerationBijection inputs) source target ->
  Prelude.map (renamedGuardAction (tapeNameBijection map)) (nativeClassLabels ne (birthClass (eventChild source)) (reducedTrace reductionL)) =
    nativeClassLabels ne (birthClass (eventChild target)) (reducedTrace reductionR)
bilateralReducedBirthWord ne ke protocol left right inputs births premisesL premisesR uniqueL uniqueR reductionL reductionR map source target ps pt paired =
  trans (cong (Prelude.map (renamedGuardAction (tapeNameBijection map)) . Prelude.map snd)
    (retainedBirthClass ne ke protocol (leftChronologyScan births) reductionL uniqueL source ps))
    (trans (cong (\first => [first]) (stableRenamedRetainedInsert ne ke protocol left right inputs births premisesL premisesR uniqueL uniqueR
      reductionL reductionR map source target ps pt paired))
      (sym (cong (Prelude.map snd) (retainedBirthClass ne ke protocol (rightChronologyScan births) reductionR uniqueR target pt))))

private
0 retainedCountAsSites : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> {initial, final : SystemState name key value world error} -> (trace : Transitions initial final) ->
  (events : List (RegistrationEvent name key world error value)) -> (kind : Bool) ->
  (event : RegistrationEvent name key world error value) -> Elem event events ->
  countControl ne kind (eventChildGeneration event) (referenceControlRows (retainedControlWord ne (birthStamps events) id (l3r13ControlRoster ne 0 [] trace))) =
  length (stampedControlPositions ne kind (eventChildGeneration event) (l3r13ControlRoster ne 0 [] trace))
retainedCountAsSites ne trace events kind event inside = trans
  (referenceControlCount ne kind (eventChildGeneration event) (retainedControlWord ne (birthStamps events) id (l3r13ControlRoster ne 0 [] trace)))
  (retainedScanControlCount ne kind (eventChildGeneration event) (birthStamps events) (stampOccurs inside) (l3r13ControlRoster ne 0 [] trace))

private
0 mapUniform : {a, b : Type} -> (f : a -> b) -> (count : Nat) -> (label : a) -> map f (replicate count label) = replicate count (f label)
mapUniform f Z label = Refl
mapUniform f (S count) label = cong (f label ::) (mapUniform f count label)

private
0 renamedControl : {name, key, world, error : Type} -> {value : key -> Type} ->
  (renaming : NameBijection name) -> (kind : Bool) -> (a, b : name) -> renameForward renaming a = b ->
  renamedGuardAction renaming (generatedOrchestrationAction name key world error value kind a) = generatedOrchestrationAction name key world error value kind b
renamedControl renaming False a b same = cong ORetire same
renamedControl renaming True a b same = cong ORemove same

||| Entire control classes agree under the finite accepted map, including
||| multiplicity. Relative order of matched different generations is not
||| used here, nor is the existence of an endpoint resident.
export
0 bilateralReducedControlWord : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (protocol : RegistrationProtocol key value world error) ->
  {initial, finalL, finalR : SystemState name key value world error} ->
  (left : Transitions initial finalL) -> (right : Transitions initial finalR) ->
  (inputs : SameOrchestrationModuloGenerated ne ke left right) ->
  (births : O20PairedNativeChronologies name key world error value ne (generatedGenerationBijection inputs) left right
    (leftFinalIndex (generatedRegistrationTree inputs)) (rightFinalIndex (generatedRegistrationTree inputs))) ->
  GeneratedOrchestrationPaired name key world error value ne left right (generatedGenerationBijection inputs) ->
  ReplayInvariantBundle name key world error value protocol ne ke left -> ReplayInvariantBundle name key world error value protocol ne ke right ->
  UniqueRawNameInsertions name key world error value ne ke left ->
  UniqueRawNameInsertions name key world error value ne ke right ->
  (reductionL : ClosingFreeReduction name key world error value protocol ne ke left) ->
  (reductionR : ClosingFreeReduction name key world error value protocol ne ke right) ->
  (map : StableTapeRenaming inputs births) -> (source, target : RegistrationEvent name key world error value) ->
  Elem source (leftChronology births) -> Elem target (rightChronology births) ->
  RegistrationEventMatch (generatedGenerationBijection inputs) source target -> (kind : Bool) ->
  Prelude.map (renamedGuardAction (tapeNameBijection map)) (nativeClassLabels ne (controlClass kind (eventChild source)) (reducedTrace reductionL)) =
    nativeClassLabels ne (controlClass kind (eventChild target)) (reducedTrace reductionR)
bilateralReducedControlWord {name} {key} {world} {error} {value} ne ke protocol left right inputs births controls capL capR uniqueL uniqueR
    reductionL reductionR map source target ps pt paired kind =
  trans (cong (Prelude.map (renamedGuardAction (tapeNameBijection map)) . Prelude.map snd)
    (reducedRetainedControlClass ne ke protocol left (leftChronologyScan births) capL reductionL uniqueL source ps kind))
    (trans (cong (Prelude.map (renamedGuardAction (tapeNameBijection map))) (mapUniform snd nL entryL))
      (trans (mapUniform (renamedGuardAction (tapeNameBijection map)) nL (snd entryL))
        (trans (cong2 replicate counts sameAction)
          (trans (sym (mapUniform snd nR entryR)) (sym (cong (Prelude.map snd)
            (reducedRetainedControlClass ne ke protocol right (rightChronologyScan births) capR reductionR uniqueR target pt kind)))))))
  where
    0 nL : Nat
    nL = countControl ne kind (eventChildGeneration source)
      (referenceControlRows (retainedControlWord ne (birthStamps (leftChronology births)) id (l3r13ControlRoster ne 0 [] left)))

    0 nR : Nat
    nR = countControl ne kind (eventChildGeneration target)
      (referenceControlRows (retainedControlWord ne (birthStamps (rightChronology births)) id (l3r13ControlRoster ne 0 [] right)))

    0 entryL : (DecodeClass name, Action name key value world error)
    entryL = (controlClass kind (eventChild source), generatedOrchestrationAction name key world error value kind (eventChild source))

    0 entryR : (DecodeClass name, Action name key value world error)
    entryR = (controlClass kind (eventChild target), generatedOrchestrationAction name key world error value kind (eventChild target))

    0 counts : nL = nR
    counts = trans (retainedCountAsSites ne left (leftChronology births) kind source ps)
      (trans (pairedStampedControlMultiplicity ne left right (generatedGenerationBijection inputs) controls (eventChildGeneration source) kind)
        (trans (cong (\stamp => length (stampedControlPositions ne kind stamp (l3r13ControlRoster ne 0 [] right))) (matchedChildGeneration paired))
          (sym (retainedCountAsSites ne right (rightChronology births) kind target pt))))

    0 sameAction : renamedGuardAction (tapeNameBijection map) (snd entryL) = snd entryR
    sameAction = renamedControl (tapeNameBijection map) kind (eventChild source) (eventChild target)
      (trans (cong (renameForward (tapeNameBijection map)) (sym (eventStampOwnsChild (leftChronologyScan births) source ps)))
        (trans (tapeBirthMapped map (eventChildGeneration source) (Right (stampOccurs ps)))
          (trans (cong generationName (matchedChildGeneration paired)) (eventStampOwnsChild (rightChronologyScan births) target pt))))

private
0 activeOriginInAddressDomain : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (protocol : RegistrationProtocol key value world error) ->
  {initial, final : SystemState name key value world error} -> (original : Transitions initial final) ->
  {index : RegistrationIndexState name} -> {events : List (RegistrationEvent name key world error value)} ->
  O20NativeActivationScan ne 0 emptyRegistrationIndex original index events ->
  CanonicalizationPremises name key world error value protocol ne ke original ->
  UniqueRawNameInsertions name key world error value ne ke original ->
  (reduction : ClosingFreeReduction name key world error value protocol ne ke original) ->
  (actor : name) -> L3R65ActiveRow ne final actor -> (stamp : RegistrationGeneration name) ->
  CurrentGenerationBirth name key world error value original actor stamp -> RetainedBirthDomain original events stamp
activeOriginInAddressDomain {name} {key} {world} {error} {value} ne ke protocol original scan premises unique reduction actor active stamp current =
  case reductionActiveRow ne reduction actor active of
    (MkL3R65ActiveRow component parent bit table undo view found ** _) => locate parent component
      (rawMetadataBirthAtPrefix name key world error value ne ke (reducedTrace reduction) (reducedTrace reduction) NoTransitions
        (currentBirthTraceAppendEmpty name key world error value (reducedTrace reduction))
        (replayAligned (chainReplayCapital (reducedPremises reduction))) (replayInitialEmpty (chainReplayCapital premises))
        actor (MkFiber component parent bit table (Active undo view)) found)
  where
    0 locate : (parent : Parent name) -> (component : Component key value world error) ->
      LocatedActionOccurrence (OInsert actor parent component) (reducedTrace reduction) -> RetainedBirthDomain original events stamp
    locate parent component hit = replace {p = RetainedBirthDomain original events}
      (trans (cong (MkRegistrationGeneration actor) (uniqueInsertionPosition unique actor parent (currentBirthParent current) component (currentBirthComponent current)
        (replayActionOrigin (reductionOccurrenceCorrespondence reduction) hit) (currentLocatedBirth current))) (sym (currentBirthStampExact current)))
      (reducedBirthInAddressDomain ne ke protocol original scan premises reduction parent hit)

||| The name extension on all historical retained births restricts to the
||| accepted endpoint bijection on the actual support owners. Comparing
||| episode labels therefore does not pick two different name correspondences.
export
0 stableTapeMapOnSupport : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (protocol : RegistrationProtocol key value world error) ->
  {initial, finalL, finalR : SystemState name key value world error} ->
  (left : Transitions initial finalL) -> (right : Transitions initial finalR) ->
  (inputs : SameOrchestrationModuloGenerated ne ke left right) ->
  (births : O20PairedNativeChronologies name key world error value ne (generatedGenerationBijection inputs) left right
    (leftFinalIndex (generatedRegistrationTree inputs)) (rightFinalIndex (generatedRegistrationTree inputs))) ->
  ReplayInvariantBundle name key world error value protocol ne ke left ->
  ReplayInvariantBundle name key world error value protocol ne ke right ->
  UniqueRawNameInsertions name key world error value ne ke left ->
  ClosingFreeReduction name key world error value protocol ne ke left ->
  (map : StableTapeRenaming inputs births) -> (actor : name) -> L3R65ActiveRow ne finalL actor ->
  renameForward (tapeNameBijection map) actor = renameForward (currentNameBijection (endpointRenaming inputs)) actor
stableTapeMapOnSupport {name} {key} {world} {error} {value} ne ke protocol left right inputs births capL capR uniqueL reduction map actor active =
  case acceptedSupportedForwardDomain name key world error value ne ke left right inputs
      (replayAligned capL) (replayAligned capR) (replayInitialEmpty capL) actor (supported active) of
    (stampL ** stampR ** fiber ** (foundL, foundR, moved, _)) => pair stampL stampR moved
      (acceptedLeftCurrentBirth name key world error value ne left right (generatedGenerationBijection inputs)
        (generatedRegistrationTree inputs) actor stampL foundL)
      (acceptedRightCurrentBirth name key world error value ne left right (generatedGenerationBijection inputs)
        (generatedRegistrationTree inputs) (renameForward (currentNameBijection (endpointRenaming inputs)) actor) stampR foundR)
  where
    0 supported : L3R65ActiveRow ne finalL actor -> isSupported @{ne} @{ke} actor finalL = True
    supported (MkL3R65ActiveRow component parent bit table undo view found) = trans (replaySupportMatchesActive capL actor)
      (l3r47ActiveAtLookup ne finalL actor (MkFiber component parent bit table (Active undo view)) found)

    0 pair : (stampL, stampR : RegistrationGeneration name) -> generationForward (generatedGenerationBijection inputs) stampL = stampR ->
      CurrentGenerationBirth name key world error value left actor stampL ->
      CurrentGenerationBirth name key world error value right (renameForward (currentNameBijection (endpointRenaming inputs)) actor) stampR ->
      renameForward (tapeNameBijection map) actor = renameForward (currentNameBijection (endpointRenaming inputs)) actor
    pair stampL stampR moved bornL bornR = trans
      (cong (renameForward (tapeNameBijection map) . generationName) (sym (currentBirthStampExact bornL)))
      (trans (tapeBirthMapped map stampL (activeOriginInAddressDomain ne ke protocol left (leftChronologyScan births)
        (MkCanonicalizationPremises capL) uniqueL reduction actor active stampL bornL))
        (trans (cong generationName moved) (cong generationName (currentBirthStampExact bornR))))

private
0 renameYieldWord : {name, key, world, error : Type} -> {value : key -> Type} -> {stage : Type} ->
  (bijection : NameBijection name) -> (actor : name) -> (program : List stage) ->
  map (renamedGuardAction {key} {world} {error} {value} bijection) (yieldWord actor program) = yieldWord (renameForward bijection actor) program
renameYieldWord bijection actor [] = Refl
renameYieldWord bijection actor (_ :: rest) = cong (LAdvance (renameForward bijection actor) ::) (renameYieldWord bijection actor rest)

private
0 renameActivationWord : {name, key, world, error : Type} -> {value : key -> Type} -> {stage : Type} ->
  (bijection : NameBijection name) -> (actor : name) -> (program : List stage) ->
  map (renamedGuardAction {key} {world} {error} {value} bijection) (activationWord actor program) = activationWord (renameForward bijection actor) program
renameActivationWord bijection actor [] = Refl
renameActivationWord bijection actor (head :: rest) = cong (LBegin (renameForward bijection actor) ::) (renameYieldWord bijection actor (head :: rest))

||| The per-owner program projection is literal and complete on both
||| independently reduced tapes, at the same raw map as their retained
||| birth/control projections (including empty-program Finish).
export
0 bilateralReducedActivationWord : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (protocol : RegistrationProtocol key value world error) ->
  {initial, finalL, finalR : SystemState name key value world error} ->
  (left : Transitions initial finalL) -> (right : Transitions initial finalR) ->
  (inputs : SameOrchestrationModuloGenerated ne ke left right) ->
  (births : O20PairedNativeChronologies name key world error value ne (generatedGenerationBijection inputs) left right
    (leftFinalIndex (generatedRegistrationTree inputs)) (rightFinalIndex (generatedRegistrationTree inputs))) ->
  ReplayInvariantBundle name key world error value protocol ne ke left -> ReplayInvariantBundle name key world error value protocol ne ke right ->
  UniqueRawNameInsertions name key world error value ne ke left ->
  (reductionL : ClosingFreeReduction name key world error value protocol ne ke left) ->
  (reductionR : ClosingFreeReduction name key world error value protocol ne ke right) ->
  (map : StableTapeRenaming inputs births) -> (actor : name) -> PairedSupportedActivation inputs actor ->
  Prelude.map (renamedGuardAction (tapeNameBijection map)) (nativeClassLabels ne (activationClass actor) (reducedTrace reductionL)) =
    nativeClassLabels ne (activationClass (renameForward (tapeNameBijection map) actor)) (reducedTrace reductionR)
bilateralReducedActivationWord ne ke protocol left right inputs births capL capR uniqueL reductionL reductionR map actor paired =
  trans (cong (Prelude.map (renamedGuardAction (tapeNameBijection map))) leftWord)
    (trans (cong (Prelude.map (renamedGuardAction (tapeNameBijection map))) (cong (\c => activationWord actor (componentProgram c)) (leftActivationComponent paired)))
      (trans (renameActivationWord (tapeNameBijection map) actor (componentProgram (activationComponent paired)))
        (trans rightProgram (trans (sym rightWord) (cong (\who => nativeClassLabels ne (activationClass who) (reducedTrace reductionR)) (sym sameActor))))))
  where
    0 transformed : name
    transformed = renameForward (currentNameBijection (endpointRenaming inputs)) actor

    0 sameActor : renameForward (tapeNameBijection map) actor = transformed
    sameActor = stableTapeMapOnSupport ne ke protocol left right inputs births capL capR uniqueL reductionL map actor (leftActivationRow paired)

    0 dropPair : {name, key, world, error : Type} -> {value : key -> Type} ->
      (actor : name) -> (actions : List (Action name key value world error)) -> Prelude.map snd (Prelude.map (activationClass actor,) actions) = actions
    dropPair actor [] = Refl
    dropPair actor (head :: rest) = cong (head ::) (dropPair actor rest)

    0 leftWord : nativeClassLabels ne (activationClass actor) (reducedTrace reductionL) =
      activationWord actor (componentProgram (activeComponent (leftActivationRow paired)))
    leftWord = trans (cong (Prelude.map snd) (reducedActiveClassWord ne ke protocol reductionL actor (leftActivationRow paired))) (dropPair actor _)

    0 rightWord : nativeClassLabels ne (activationClass transformed) (reducedTrace reductionR) =
      activationWord transformed (componentProgram (activeComponent (rightActivationRow paired)))
    rightWord = trans (cong (Prelude.map snd) (reducedActiveClassWord ne ke protocol reductionR transformed (rightActivationRow paired))) (dropPair transformed _)

    0 rightProgram : activationWord (renameForward (tapeNameBijection map) actor) (componentProgram (activationComponent paired)) =
      activationWord transformed (componentProgram (activeComponent (rightActivationRow paired)))
    rightProgram = cong2 (\a, c => activationWord a (componentProgram c)) sameActor (sym (rightActivationComponent paired))

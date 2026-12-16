module DGamma.CP5CanonicalStableSupportRank

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP4SupportQuiescence
import DGamma.CP5CanonicalBilateralClassReadback
import DGamma.CP5CanonicalBilateralProjection
import DGamma.CP5CanonicalClassAlphabet
import DGamma.CP5CanonicalDecodeReduced
import DGamma.CP5CanonicalReducedClasses
import DGamma.CP5CanonicalPhysicalClasses
import DGamma.CP5CanonicalRetainedInputs
import DGamma.CP5CanonicalStableSlotsExact
import DGamma.CP5UniqueRawNameInsertions
import DGamma.CP5CanonicalEpisodeRoster
import DGamma.CP5CanonicalStableBirth
import DGamma.CP5CanonicalStablePathTransport
import DGamma.CP5CanonicalStableRenaming
import DGamma.CP5CanonicalStableScope
import DGamma.CP5CanonicalStableSlots
import DGamma.CP5ConfluenceDeletionChainSpike
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5ConfluenceRenamingCompositionSpike
import DGamma.CP5CurrentGenerationBirthSpike
import DGamma.CP5L3R65ActiveRow
import DGamma.CP5NativeEpisodeAlignment
import DGamma.CP5O20ChronologyPairingSpike
import DGamma.CP5O20GlobalActivationHistorySpike
import DGamma.CP5CanonicalStableSibling
import DGamma.CP5L3R22LocateRetainedCut
import Data.List.Elem
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

private
0 rankAtActiveRow : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (protocol : RegistrationProtocol key value world error) -> (end : SystemState name key value world error) ->
  (actor : name) -> (row : L3R65ActiveRow ne end actor) ->
  rankAtName ne protocol end actor = maybe 0 id (registrationRank protocol (activeComponent row))
rankAtActiveRow ne protocol end actor (MkL3R65ActiveRow component parent bit table undo view found) = rewrite found in Refl

||| Stable priority for an actual support owner is independent of the order
||| in which either original registry enumerates its support. The rank is
||| the common literal component's protocol rank; the tie address is the
||| independently authenticated retained/root path in that native source.
export
0 pairedSupportRankAndAddress : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (protocol : RegistrationProtocol key value world error) ->
  {initial, finalL, finalR : SystemState name key value world error} ->
  (left : Transitions initial finalL) -> (right : Transitions initial finalR) -> (inputs : SameOrchestrationModuloGenerated ne ke left right) ->
  (births : O20PairedNativeChronologies name key world error value ne (generatedGenerationBijection inputs) left right
    (leftFinalIndex (generatedRegistrationTree inputs)) (rightFinalIndex (generatedRegistrationTree inputs))) ->
  (capital : NativeEpisodeInputs protocol inputs) ->
  (reductionL : ClosingFreeReduction name key world error value protocol ne ke left) ->
  (reductionR : ClosingFreeReduction name key world error value protocol ne ke right) ->
  (tapeMap : StableTapeRenaming inputs births) -> (actor : name) -> isSupported @{ne} @{ke} actor finalL = True ->
  (rankAtName ne protocol finalL actor = rankAtName ne protocol finalR (renameForward (tapeNameBijection tapeMap) actor),
   slotAddressByOwner ne (rootBirthAnchors 0 left) (leftChronology births) (transitionCount left) actor =
   slotAddressByOwner ne (rootBirthAnchors 0 right) (rightChronology births) (transitionCount right) (renameForward (tapeNameBijection tapeMap) actor))
pairedSupportRankAndAddress {name} {key} {world} {error} {value} ne ke protocol {finalL} {finalR} left right inputs births capital reductionL reductionR tapeMap actor supports =
  join (pairedSupportedActivation inputs capital actor supports)
  where
    0 join : PairedSupportedActivation inputs actor ->
      (rankAtName ne protocol finalL actor = rankAtName ne protocol finalR (renameForward (tapeNameBijection tapeMap) actor),
       slotAddressByOwner ne (rootBirthAnchors 0 left) (leftChronology births) (transitionCount left) actor =
       slotAddressByOwner ne (rootBirthAnchors 0 right) (rightChronology births) (transitionCount right) (renameForward (tapeNameBijection tapeMap) actor))
    join paired = (trans (rankAtActiveRow ne protocol finalL actor (leftActivationRow paired))
        (trans (cong (maybe 0 id . registrationRank protocol) (trans (leftActivationComponent paired) (sym (rightActivationComponent paired))))
          (trans (sym (rankAtActiveRow ne protocol finalR (renameForward (currentNameBijection (endpointRenaming inputs)) actor) (rightActivationRow paired)))
            (cong (rankAtName ne protocol finalR) (sym (stableTapeMapOnSupport ne ke protocol left right inputs births
              (nativeLeftReplay capital) (nativeRightReplay capital) (nativeLeftUnique capital) reductionL tapeMap actor (leftActivationRow paired)))))),
      case acceptedSupportedForwardDomain name key world error value ne ke left right inputs
          (replayAligned (nativeLeftReplay capital)) (replayAligned (nativeRightReplay capital)) (replayInitialEmpty (nativeLeftReplay capital)) actor supports of
        (stampL ** stampR ** _ ** (knownL, _, _, _)) => address stampL
          (acceptedLeftCurrentBirth name key world error value ne left right (generatedGenerationBijection inputs)
            (generatedRegistrationTree inputs) actor stampL knownL))
      where
        0 address : (stamp : RegistrationGeneration name) -> CurrentGenerationBirth name key world error value left actor stamp ->
          slotAddressByOwner ne (rootBirthAnchors 0 left) (leftChronology births) (transitionCount left) actor =
            slotAddressByOwner ne (rootBirthAnchors 0 right) (rightChronology births) (transitionCount right) (renameForward (tapeNameBijection tapeMap) actor)
        address stamp born = trans
          (cong (slotAddressByOwner ne (rootBirthAnchors 0 left) (leftChronology births) (transitionCount left)) (sym (cong generationName (currentBirthStampExact born))))
          (trans (pairedNativeOwnerAddress ne ke protocol left right inputs births (MkCanonicalizationPremises (nativeLeftReplay capital))
            (MkCanonicalizationPremises (nativeRightReplay capital)) (nativeLeftUnique capital) (nativeRightUnique capital) reductionL reductionR stamp domain)
            (cong (slotAddressByOwner ne (rootBirthAnchors 0 right) (rightChronology births) (transitionCount right))
              (trans (sym (tapeBirthMapped tapeMap stamp domain))
                (cong (renameForward (tapeNameBijection tapeMap) . generationName) (currentBirthStampExact born)))))
          where
            0 domain : RetainedBirthDomain left (leftChronology births) stamp
            domain = activeOriginInAddressDomain ne ke protocol left (leftChronologyScan births) (MkCanonicalizationPremises (nativeLeftReplay capital))
              (nativeLeftUnique capital) reductionL actor (leftActivationRow paired) stamp born

private
0 installedTapeEnd : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {actor : name} -> {first, final : SystemState name key value world error} ->
  {trace : Transitions first final} -> InstalledTrace name key world error value ne ke actor trace -> installedAt @{ne} actor final = True
installedTapeEnd (InstalledEnd found) = found
installedTapeEnd (InstalledStep _ _ _ _ _ later) = installedTapeEnd later

private
0 installedQuietActive : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (actor : name) -> (end : SystemState name key value world error) ->
  quiet @{ne} @{ke} end = True -> installedAt @{ne} actor end = True -> supportedActiveAt @{ne} actor end = True
installedQuietActive ne ke actor end quietEnd installed with (lookupFiber @{ne} actor (registry end)) proof found
  installedQuietActive ne ke actor end quietEnd Refl | Nothing impossible
  installedQuietActive ne ke actor end quietEnd Refl | Just (MkFiber component parent bit table (Inactive outcome)) impossible
  installedQuietActive ne ke actor end quietEnd installed | Just (MkFiber component parent bit table (Active undo view)) = Refl
  installedQuietActive ne ke actor end quietEnd installed | Just (MkFiber component parent bit table (Reloading rest undo view)) =
    void (absurd (quietFiberFromState ne ke end quietEnd actor (MkFiber component parent bit table (Reloading rest undo view)) found))
  installedQuietActive ne ke actor end quietEnd installed | Just (MkFiber component parent bit table (Unloading undo view outcome)) =
    void (absurd (quietFiberFromState ne ke end quietEnd actor (MkFiber component parent bit table (Unloading undo view outcome)) found))

||| A retained registration's parent is an actual supported episode owner
||| at its original endpoint, even if the child has been removed already.
export
0 retainedParentSupported : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (protocol : RegistrationProtocol key value world error) ->
  {initial, final : SystemState name key value world error} -> {trace : Transitions initial final} ->
  ReplayInvariantBundle name key world error value protocol ne ke trace ->
  {index : RegistrationIndexState name} -> {events : List (RegistrationEvent name key world error value)} ->
  O20NativeActivationScan ne 0 emptyRegistrationIndex trace index events ->
  (event : RegistrationEvent name key world error value) -> Elem event events -> isSupported @{ne} @{ke} (eventParent event) final = True
retainedParentSupported ne ke protocol {final} replay scan event member =
  trans (replaySupportMatchesActive replay (eventParent event))
    (installedQuietActive ne ke (eventParent event) final (replayQuiet replay) (installedTapeEnd
      (retainedPostBirthInstalled ne ke protocol (replayAligned replay) (replayDiscipline replay) (l3r22LocateRetainedCut scan event member))))

private
0 retainedPriorityOwner : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> {ke : DecEq key} -> {initial, final : SystemState name key value world error} -> {trace : Transitions initial final} ->
  {index : RegistrationIndexState name} -> (events : List (RegistrationEvent name key world error value)) ->
  O20NativeActivationScan ne 0 emptyRegistrationIndex trace index events -> UniqueRawNameInsertions name key world error value ne ke trace ->
  (event : RegistrationEvent name key world error value) -> Elem event events ->
  (sort : RetainedInputClass) -> slotPriorityOwner ne events (fst (classForRetainedInput sort (eventChild event))) (eventChild event) = eventParent event
retainedPriorityOwner ne {trace} events scan unique event inList sort = inspect sort lookupByName
  (nativeRetainedEventRead (generationDictionary @{ne}) scan unique event inList)
  where
    0 lookupByName : nameStamp ne (eventChild event) (birthStamps events) = Just (eventChildGeneration event)
    lookupByName = trans (cong (\owner => nameStamp ne owner (birthStamps events)) (sym (eventStampOwnsChild scan event inList)))
      (nameStampExact ne (birthStamps events)
        (\a, b, pa, pb => nativeDomainRawInjective trace scan unique a b (Right pa) (Right pb))
        (eventChildGeneration event) (stampOccurs inList))

    0 inspect : (sort : RetainedInputClass) -> nameStamp ne (eventChild event) (birthStamps events) = Just (eventChildGeneration event) ->
      retainedEventAt (generationDictionary @{ne}) (eventChildGeneration event) events = Just event ->
      slotPriorityOwner ne events (fst (classForRetainedInput sort (eventChild event))) (eventChild event) = eventParent event
    inspect ChildInputBirth readName readEvent = rewrite readName in rewrite readEvent in Refl
    inspect ChildInputRetire readName readEvent = rewrite readName in rewrite readEvent in Refl
    inspect ChildInputRemove readName readEvent = rewrite readName in rewrite readEvent in Refl

private
0 scopeName : {name, key, world, error : Type} -> {value : key -> Type} ->
  {a, b, p, q : name} -> {x, y : Component key value world error} ->
  the (Action name key value world error) (OInsert a (ChildOf p) x) = OInsert b (ChildOf q) y -> p = q
scopeName Refl = Refl

||| All retained orchestration uses the stable protocol rank and address of
||| its supported parent. Its own birth address and kind make the tie key;
||| neither source's registry order or absolute birth position enters it.
export
0 pairedRetainedInputPriority : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (protocol : RegistrationProtocol key value world error) ->
  {initial, finalL, finalR : SystemState name key value world error} ->
  (left : Transitions initial finalL) -> (right : Transitions initial finalR) -> (inputs : SameOrchestrationModuloGenerated ne ke left right) ->
  (births : O20PairedNativeChronologies name key world error value ne (generatedGenerationBijection inputs) left right
    (leftFinalIndex (generatedRegistrationTree inputs)) (rightFinalIndex (generatedRegistrationTree inputs))) ->
  (capital : NativeEpisodeInputs protocol inputs) ->
  (reductionL : ClosingFreeReduction name key world error value protocol ne ke left) ->
  (reductionR : ClosingFreeReduction name key world error value protocol ne ke right) ->
  (tapeMap : StableTapeRenaming inputs births) -> (source, target : RegistrationEvent name key world error value) ->
  Elem source (leftChronology births) -> Elem target (rightChronology births) ->
  RegistrationEventMatch (generatedGenerationBijection inputs) source target -> (sort : RetainedInputClass) ->
  stableClassPrefix ne protocol finalL (rootBirthAnchors 0 left) (leftChronology births) (transitionCount left) (classForRetainedInput sort (eventChild source)) =
  stableClassPrefix ne protocol finalR (rootBirthAnchors 0 right) (rightChronology births) (transitionCount right) (classForRetainedInput sort (eventChild target))
pairedRetainedInputPriority ne ke protocol {finalL} {finalR} left right inputs births capital reductionL reductionR tapeMap source target inL inR paired sort =
  compare (pairedSupportRankAndAddress ne ke protocol left right inputs births capital reductionL reductionR tapeMap (eventParent source)
    (retainedParentSupported ne ke protocol (nativeLeftReplay capital) (leftChronologyScan births) source inL))
  where
    0 parentNameMapped : renameForward (tapeNameBijection tapeMap) (eventParent source) = eventParent target
    parentNameMapped = scopeName (stableRenamedRetainedInsert ne ke protocol left right inputs births (MkCanonicalizationPremises (nativeLeftReplay capital))
      (MkCanonicalizationPremises (nativeRightReplay capital)) (nativeLeftUnique capital) (nativeRightUnique capital) reductionL reductionR tapeMap source target inL inR paired)

    0 childAddress : slotAddressByOwner ne (rootBirthAnchors 0 left) (leftChronology births) (transitionCount left) (eventChild source) =
      slotAddressByOwner ne (rootBirthAnchors 0 right) (rightChronology births) (transitionCount right) (eventChild target)
    childAddress = trans (cong (slotAddressByOwner ne (rootBirthAnchors 0 left) (leftChronology births) (transitionCount left))
      (sym (eventStampOwnsChild (leftChronologyScan births) source inL)))
      (trans (pairedNativeOwnerAddress ne ke protocol left right inputs births (MkCanonicalizationPremises (nativeLeftReplay capital))
        (MkCanonicalizationPremises (nativeRightReplay capital)) (nativeLeftUnique capital) (nativeRightUnique capital) reductionL reductionR
        (eventChildGeneration source) (Right (stampOccurs inL)))
        (cong (slotAddressByOwner ne (rootBirthAnchors 0 right) (rightChronology births) (transitionCount right))
          (trans (cong generationName (matchedChildGeneration paired)) (eventStampOwnsChild (rightChronologyScan births) target inR))))

    0 prefixWitness : (state : SystemState name key value world error) -> (roots : List (RegistrationGeneration name)) ->
      (events : List (RegistrationEvent name key world error value)) -> (fuel : Nat) -> (class : RetainedInputClass) ->
      (owner, parent : name) -> slotPriorityOwner ne events (fst (classForRetainedInput class owner)) owner = parent ->
      stableClassPrefix ne protocol state roots events fuel (classForRetainedInput class owner) =
        S (rankAtName ne protocol state parent) :: optionalAddress (slotAddressByOwner ne roots events fuel parent) ++
          (fst (classForRetainedInput class owner) :: optionalAddress (slotAddressByOwner ne roots events fuel owner))
    prefixWitness state roots events fuel ChildInputBirth owner parent exact = rewrite exact in Refl
    prefixWitness state roots events fuel ChildInputRetire owner parent exact = rewrite exact in Refl
    prefixWitness state roots events fuel ChildInputRemove owner parent exact = rewrite exact in Refl

    0 core : (rankAtName ne protocol finalL (eventParent source) = rankAtName ne protocol finalR (eventParent target)) ->
      (slotAddressByOwner ne (rootBirthAnchors 0 left) (leftChronology births) (transitionCount left) (eventParent source) =
       slotAddressByOwner ne (rootBirthAnchors 0 right) (rightChronology births) (transitionCount right) (eventParent target)) ->
      stableClassPrefix ne protocol finalL (rootBirthAnchors 0 left) (leftChronology births) (transitionCount left) (classForRetainedInput sort (eventChild source)) =
        stableClassPrefix ne protocol finalR (rootBirthAnchors 0 right) (rightChronology births) (transitionCount right) (classForRetainedInput sort (eventChild target))
    core ranks parentAddress = trans (prefixWitness finalL (rootBirthAnchors 0 left) (leftChronology births) (transitionCount left) sort
      (eventChild source) (eventParent source) (retainedPriorityOwner ne (leftChronology births) (leftChronologyScan births) (nativeLeftUnique capital) source inL sort))
      (trans (cong2 (::) (cong S ranks) (cong2 (++) (cong optionalAddress parentAddress)
        (cong2 (::) (sameKind sort (eventChild source) (eventChild target)) (cong optionalAddress childAddress))))
        (sym (prefixWitness finalR (rootBirthAnchors 0 right) (rightChronology births) (transitionCount right) sort
          (eventChild target) (eventParent target) (retainedPriorityOwner ne (rightChronology births) (rightChronologyScan births) (nativeRightUnique capital) target inR sort))))
      where
        0 sameKind : (class : RetainedInputClass) -> (a, b : name) -> fst (classForRetainedInput class a) = fst (classForRetainedInput class b)
        sameKind ChildInputBirth _ _ = Refl
        sameKind ChildInputRetire _ _ = Refl
        sameKind ChildInputRemove _ _ = Refl

    0 compare : (rankAtName ne protocol finalL (eventParent source) = rankAtName ne protocol finalR (renameForward (tapeNameBijection tapeMap) (eventParent source)),
       slotAddressByOwner ne (rootBirthAnchors 0 left) (leftChronology births) (transitionCount left) (eventParent source) =
       slotAddressByOwner ne (rootBirthAnchors 0 right) (rightChronology births) (transitionCount right) (renameForward (tapeNameBijection tapeMap) (eventParent source))) ->
      stableClassPrefix ne protocol finalL (rootBirthAnchors 0 left) (leftChronology births) (transitionCount left) (classForRetainedInput sort (eventChild source)) =
        stableClassPrefix ne protocol finalR (rootBirthAnchors 0 right) (rightChronology births) (transitionCount right) (classForRetainedInput sort (eventChild target))
    compare (sameRank, sameAddress) = core (trans sameRank (cong (rankAtName ne protocol finalR) parentNameMapped))
      (trans sameAddress (cong (slotAddressByOwner ne (rootBirthAnchors 0 right) (rightChronology births) (transitionCount right)) parentNameMapped))

||| Native semantic prefixes agree on every inhabited class. Empty classes
||| need no address or rank, and cannot introduce a fallback tie key.
export
0 pairedInhabitedNativePrefix : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (protocol : RegistrationProtocol key value world error) ->
  {initial, finalL, finalR : SystemState name key value world error} ->
  (left : Transitions initial finalL) -> (right : Transitions initial finalR) -> (inputs : SameOrchestrationModuloGenerated ne ke left right) ->
  (births : O20PairedNativeChronologies name key world error value ne (generatedGenerationBijection inputs) left right
    (leftFinalIndex (generatedRegistrationTree inputs)) (rightFinalIndex (generatedRegistrationTree inputs))) ->
  (capital : NativeEpisodeInputs protocol inputs) ->
  (reductionL : ClosingFreeReduction name key world error value protocol ne ke left) ->
  (reductionR : ClosingFreeReduction name key world error value protocol ne ke right) ->
  (tapeMap : StableTapeRenaming inputs births) -> (group : DecodeClass name) -> ValidClass group ->
  Not (nativeClassLabels ne group (reducedTrace reductionL) = []) ->
  stableClassPrefix ne protocol finalL (rootBirthAnchors 0 left) (leftChronology births) (transitionCount left) group =
  stableClassPrefix ne protocol finalR (rootBirthAnchors 0 right) (rightChronology births) (transitionCount right)
    (fst group, map (renameForward (tapeNameBijection tapeMap)) (snd group))
pairedInhabitedNativePrefix {name} {key} {world} {error} {value} ne ke protocol {finalL} {finalR} left right inputs births capital reductionL reductionR tapeMap group valid notEmpty =
  route group valid notEmpty
  where
    0 prefixL, prefixR : DecodeClass name -> List Nat
    prefixL = stableClassPrefix ne protocol finalL (rootBirthAnchors 0 left) (leftChronology births) (transitionCount left)
    prefixR = stableClassPrefix ne protocol finalR (rootBirthAnchors 0 right) (rightChronology births) (transitionCount right)

    0 image : name -> name
    image = renameForward (tapeNameBijection tapeMap)

    0 emptyGenerated : (sort : RetainedInputClass) -> (actor : name) ->
      ((event : RegistrationEvent name key world error value) -> Elem event (leftChronology births) -> Not (eventChild event = actor)) ->
      nativeClassLabels ne (classForRetainedInput sort actor) (reducedTrace reductionL) = []
    emptyGenerated ChildInputBirth actor absent = absentBirthClass ne ke protocol left (leftChronologyScan births)
      (MkCanonicalizationPremises (nativeLeftReplay capital)) reductionL (nativeLeftUnique capital) actor absent
    emptyGenerated ChildInputRetire actor absent = cong (map snd) (reducedUnretainedControlClassEmpty ne ke protocol left
      (leftChronologyScan births) (MkCanonicalizationPremises (nativeLeftReplay capital)) reductionL False actor absent)
    emptyGenerated ChildInputRemove actor absent = cong (map snd) (reducedUnretainedControlClassEmpty ne ke protocol left
      (leftChronologyScan births) (MkCanonicalizationPremises (nativeLeftReplay capital)) reductionL True actor absent)

    0 generated : (sort : RetainedInputClass) -> (actor : name) ->
      Not (nativeClassLabels ne (classForRetainedInput sort actor) (reducedTrace reductionL) = []) ->
      prefixL (classForRetainedInput sort actor) = prefixR (classForRetainedInput sort (image actor))
    generated sort actor present = case transportRetainedClass ne births tapeMap actor of
      Left (absent, _) => void (present (emptyGenerated sort actor absent))
      Right (source ** target ** (inL, inR, rawL, rawR, paired)) => trans (cong (prefixL . classForRetainedInput sort) (sym rawL))
        (trans (pairedRetainedInputPriority ne ke protocol left right inputs births capital reductionL reductionR tapeMap source target inL inR paired sort)
          (cong (prefixR . classForRetainedInput sort) rawR))

    0 activation : (actor : name) ->
      Not (nativeClassLabels ne (activationClass actor) (reducedTrace reductionL) = []) ->
      prefixL (activationClass actor) = prefixR (activationClass (image actor))
    activation actor present = check (isSupported @{ne} @{ke} actor finalL) Refl
      where
        0 check : (bit : Bool) -> isSupported @{ne} @{ke} actor finalL = bit -> prefixL (activationClass actor) = prefixR (activationClass (image actor))
        check False absent = void (present (cong (map snd) (reducedUnsupportedClassEmpty ne ke protocol reductionL (nativeLeftReplay capital) actor absent)))
        check True supported = case pairedSupportRankAndAddress ne ke protocol left right inputs births capital reductionL reductionR tapeMap actor supported of
          (rank, address) => cong2 (::) (cong S rank) (cong (\as => optionalAddress as ++ (4 :: optionalAddress as)) address)

    0 route : (group : DecodeClass name) -> ValidClass group -> Not (nativeClassLabels ne group (reducedTrace reductionL) = []) ->
      prefixL group = prefixR (fst group, map image (snd group))
    route _ RootInputClass present = Refl
    route _ (ChildBirthClass owner) present = generated ChildInputBirth owner present
    route _ (ChildRetireClass owner) present = generated ChildInputRetire owner present
    route _ (ChildRemoveClass owner) present = generated ChildInputRemove owner present
    route _ (EpisodeActorClass owner) present = activation owner present

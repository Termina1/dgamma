module DGamma.CP5CanonicalIndependentInventory

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5CanonicalClassPermutation
import DGamma.CP5CanonicalCompleteProjection
import DGamma.CP5CanonicalDecodeReduced
import DGamma.CP5CanonicalInterleavingDecode
import DGamma.CP5CanonicalPhysicalClasses
import DGamma.CP5CanonicalStableBirth
import DGamma.CP5CanonicalStableClassPermutation
import DGamma.CP5CanonicalOccurrenceRoster
import DGamma.CP5CanonicalRetainedInputs
import DGamma.CP5CanonicalReverseInputs
import DGamma.CP5CanonicalStableRenaming
import DGamma.CP5CanonicalStableSlots
import DGamma.CP5ConfluenceDeletionChainSpike
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5NativeEpisodeAlignment
import DGamma.CP5O20ChronologyPairingSpike
import DGamma.CP5O20GlobalActivationHistorySpike
import DGamma.Effects
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

private
0 noParentUnloadOccurs : {name, key, world, error : Type} -> {value : key -> Type} -> {parent : name} ->
  {first, end : SystemState name key value world error} -> {trace : Transitions first end} ->
  NoParentUnload parent trace -> ActionOccurs (LUnload parent) trace -> Void
noParentUnloadOccurs NoParentUnloadEnd seen impossible
noParentUnloadOccurs (NoParentUnloadStep _ _ rejects _) (ActionOccursHere _ _ exact) = rejects exact
noParentUnloadOccurs (NoParentUnloadStep _ _ _ later) (ActionOccursLater _ _ seen) = noParentUnloadOccurs later seen

||| The two independent scans of one physical tape cannot disagree about
||| its retained registrations, even if they were derived from different
||| asynchronous pairing trees. Each retained/deleted conflict would assert
||| both presence and absence of an unload in the same suffix.
export
0 nativeActivationScanWordUnique : {name, key, world, error : Type} -> {value : key -> Type} -> {ne : DecEq name} ->
  {first, end : SystemState name key value world error} -> {trace : Transitions first end} ->
  {site : Nat} -> {index, finalA, finalB : RegistrationIndexState name} ->
  {as, bs : List (RegistrationEvent name key world error value)} ->
  O20NativeActivationScan ne site index trace finalA as -> O20NativeActivationScan ne site index trace finalB bs -> as = bs
nativeActivationScanWordUnique O20ActivationScanEnd O20ActivationScanEnd = Refl
nativeActivationScanWordUnique (O20ActivationScanOrdinary _ e xs shapeA _ a) (O20ActivationScanOrdinary _ e xs shapeB _ b) =
  case trans (sym shapeA) shapeB of
    Refl => nativeActivationScanWordUnique a b
nativeActivationScanWordUnique (O20ActivationScanOrdinary _ e xs shapeA ordinary a) (O20ActivationScanDeleted e xs shapeB deleted b) =
  void (absurd (trans (sym (cong isGeneratedRegistrationAction (trans (sym shapeA) shapeB))) ordinary))
nativeActivationScanWordUnique (O20ActivationScanOrdinary _ e xs shapeA ordinary a) (O20ActivationScanRetained e xs shapeB retained b) =
  void (absurd (trans (sym (cong isGeneratedRegistrationAction (trans (sym shapeA) shapeB))) ordinary))
nativeActivationScanWordUnique (O20ActivationScanDeleted e xs shapeA deleted a) (O20ActivationScanOrdinary _ e xs shapeB ordinary b) =
  void (absurd (trans (cong isGeneratedRegistrationAction (trans (sym shapeA) shapeB)) ordinary))
nativeActivationScanWordUnique (O20ActivationScanRetained e xs shapeA retained a) (O20ActivationScanOrdinary _ e xs shapeB ordinary b) =
  void (absurd (trans (cong isGeneratedRegistrationAction (trans (sym shapeA) shapeB)) ordinary))
nativeActivationScanWordUnique (O20ActivationScanDeleted e xs shapeA _ a) (O20ActivationScanDeleted e xs shapeB _ b) =
  case trans (sym shapeA) shapeB of
    Refl => nativeActivationScanWordUnique a b
nativeActivationScanWordUnique {ne} {site} {index} (O20ActivationScanRetained {child} {parent} {component} e xs shapeA _ a) (O20ActivationScanRetained e xs shapeB _ b) =
  case trans (sym shapeA) shapeB of
    Refl => cong (registrationEventAt @{ne} site index child parent component ::) (nativeActivationScanWordUnique a b)
nativeActivationScanWordUnique (O20ActivationScanDeleted e xs shapeA deleted a) (O20ActivationScanRetained e xs shapeB retained b) =
  case trans (sym shapeA) shapeB of
    Refl => void (noParentUnloadOccurs (survivingParentEpisodeOpen retained) (deletedParentEpisodeCloses deleted))
nativeActivationScanWordUnique (O20ActivationScanRetained e xs shapeA retained a) (O20ActivationScanDeleted e xs shapeB deleted b) =
  case trans (sym shapeA) shapeB of
    Refl => void (noParentUnloadOccurs (survivingParentEpisodeOpen retained) (deletedParentEpisodeCloses deleted))

private
0 reversePermutation : {a : Type} -> {xs, ys : List a} -> Permutation xs ys -> Permutation ys xs
reversePermutation PermutationDone = PermutationDone
reversePermutation (PermutationStep turn later) =
  permutationCompose (reversePermutation later) (PermutationStep (reverseTurn turn) PermutationDone)
  where
    0 reverseTurn : {as, bs : List a} -> AdjacentSwap as bs -> AdjacentSwap bs as
    reverseTurn SwapHere = SwapHere
    reverseTurn (SwapThere move) = SwapThere (reverseTurn move)

private
0 fromOtherReduction : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (protocol : RegistrationProtocol key value world error) ->
  {initial, finalL, finalR : SystemState name key value world error} ->
  (left : Transitions initial finalL) -> (right : Transitions initial finalR) ->
  (inputs : SameOrchestrationModuloGenerated ne ke left right) -> (cap : NativeEpisodeInputs protocol inputs) ->
  (roster : CommonGuardRoster inputs) ->
  (redL : ClosingFreeReduction name key world error value protocol ne ke left) ->
  (redR : ClosingFreeReduction name key world error value protocol ne ke right) ->
  Permutation (nativeReducedKeys ne left (leftChronology (retainedBirthChronologies (orchestrationSlots roster))) redL)
    (commonInputStableKeys ne protocol roster (commonGuardSlots ne roster))
fromOtherReduction ne ke protocol left right inputs cap roster redL redR =
  replace {p = \keys => Permutation keys (commonInputStableKeys ne protocol roster (commonGuardSlots ne roster))}
    (sym (pairedNativeRanksAndKeys ne ke protocol left right inputs births cap redL redR tapeMap))
    (pairedReducedStableKeyInventory ne ke protocol left right inputs roster cap redL redR tapeMap)
  where
    0 births : O20PairedNativeChronologies name key world error value ne (generatedGenerationBijection inputs) left right
      (leftFinalIndex (generatedRegistrationTree inputs)) (rightFinalIndex (generatedRegistrationTree inputs))
    births = retainedBirthChronologies (orchestrationSlots roster)

    0 tapeMap : StableTapeRenaming inputs births
    tapeMap = nativeStableTapeRenaming ne ke left right inputs births (nativeLeftUnique cap) (nativeRightUnique cap)

private
0 fromOwnReduction : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (protocol : RegistrationProtocol key value world error) ->
  {initial, finalL, finalR : SystemState name key value world error} ->
  (left : Transitions initial finalL) -> (right : Transitions initial finalR) ->
  (inputs : SameOrchestrationModuloGenerated ne ke left right) -> (cap : NativeEpisodeInputs protocol inputs) ->
  (roster : CommonGuardRoster inputs) ->
  (redR : ClosingFreeReduction name key world error value protocol ne ke right) ->
  Permutation (nativeReducedKeys ne right (rightChronology (retainedBirthChronologies (orchestrationSlots roster))) redR)
    (commonInputStableKeys ne protocol roster (commonGuardSlots ne roster))
fromOwnReduction {name} {key} {world} {error} {value} ne ke protocol {finalR} left right inputs cap roster redR =
  replace {p = Permutation _} (cong (stableKeysByClass ne prefixOf []) (stripClasses (commonGuardSlots ne roster)))
    (stableKeysFollowClasses ne prefixOf [] (classMap (reversePermutation
      (permutationFromClassWords (classEquality @{ne}) fst (map classedSlot (commonGuardSlots ne roster))
        (classedNativeWord ne (reducedTrace redR)) (commonAlphabetRightProjection ne ke protocol right inputs roster cap redR)))))
  where
    0 prefixOf : DecodeClass name -> List Nat
    prefixOf = stableClassPrefix ne protocol finalR (rootBirthAnchors 0 right)
      (rightChronology (retainedBirthChronologies (orchestrationSlots roster))) (transitionCount right)

    0 stripClasses : (slots : List (GuardSlot name key world error value)) -> map fst (map classedSlot slots) = map classifySlot slots
    stripClasses [] = Refl
    stripClasses (slot :: rest) = cong (classifySlot slot ::) (stripClasses rest)

    0 classMap : {a, b : Type} -> {xs, ys : List (a, b)} -> Permutation xs ys -> Permutation (map fst xs) (map fst ys)
    classMap PermutationDone = PermutationDone
    classMap (PermutationStep turn later) = PermutationStep (classSwap turn) (classMap later)
      where
        0 classSwap : {xs, ys : List (a, b)} -> AdjacentSwap xs ys -> AdjacentSwap (map fst xs) (map fst ys)
        classSwap SwapHere = SwapHere
        classSwap (SwapThere move) = SwapThere (classSwap move)

||| The two complete rosters already have the same finite logical ID
||| inventory. Neither inherits its priorities or copied occurrences from
||| the other. The glue uses a single native left reduction and the fact
||| that two authenticated scans of that tape have the same retained word.
export
0 independentRosterKeyInventory : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (protocol : RegistrationProtocol key value world error) ->
  {initial, finalL, finalR : SystemState name key value world error} ->
  (left : Transitions initial finalL) -> (right : Transitions initial finalR) ->
  (inputs : SameOrchestrationModuloGenerated ne ke left right) -> (cap : NativeEpisodeInputs protocol inputs) ->
  (leftRoster : CommonGuardRoster (reverseOrchestrationInputs inputs)) -> (rightRoster : CommonGuardRoster inputs) ->
  Permutation (commonInputStableKeys ne protocol leftRoster (commonGuardSlots ne leftRoster))
    (commonInputStableKeys ne protocol rightRoster (commonGuardSlots ne rightRoster))
independentRosterKeyInventory {name} {key} {world} {error} {value} ne ke protocol left right inputs cap leftRoster rightRoster =
  permutationCompose (reversePermutation (fromOwnReduction ne ke protocol right left (reverseOrchestrationInputs inputs)
    (reverseEpisodeInputs inputs cap) leftRoster reductionL))
    (replace {p = \events => Permutation (nativeReducedKeys ne left events reductionL)
      (commonInputStableKeys ne protocol rightRoster (commonGuardSlots ne rightRoster))} sameScan
      (fromOtherReduction ne ke protocol left right inputs cap rightRoster reductionL reductionR))
  where
    0 reductionL : ClosingFreeReduction name key world error value protocol ne ke left
    reductionL = deleteAllClosingEpisodesSpike ne ke protocol left (MkCanonicalizationPremises (nativeLeftReplay cap))

    0 reductionR : ClosingFreeReduction name key world error value protocol ne ke right
    reductionR = deleteAllClosingEpisodesSpike ne ke protocol right (MkCanonicalizationPremises (nativeRightReplay cap))

    0 sameScan : leftChronology (retainedBirthChronologies (orchestrationSlots rightRoster)) =
      rightChronology (retainedBirthChronologies (orchestrationSlots leftRoster))
    sameScan = nativeActivationScanWordUnique
      (leftChronologyScan (retainedBirthChronologies (orchestrationSlots rightRoster)))
      (rightChronologyScan (retainedBirthChronologies (orchestrationSlots leftRoster)))

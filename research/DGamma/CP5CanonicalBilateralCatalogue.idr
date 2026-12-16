module DGamma.CP5CanonicalBilateralCatalogue

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5CanonicalCatalogRoster
import DGamma.CP5CanonicalClassAlphabet
import DGamma.CP5L3R22RetainedCut
import DGamma.CP5L3R22LocateRetainedCut
import DGamma.CP5CanonicalNativeTag
import DGamma.CP5UniqueRawNameDeletion
import DGamma.CP5UniqueRawNameInsertions
import DGamma.Metatheory
import DGamma.CP5CanonicalCatalogueTagSet
import DGamma.CP5CanonicalCursor
import DGamma.CP5CanonicalOccurrenceRoster
import DGamma.CP5CanonicalReducedRoster
import DGamma.CP5CanonicalRetainedInputs
import DGamma.CP5ConfluenceDeletionChainSpike
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5L3R9LocatedBirthDiscipline
import DGamma.CP5NativeEpisodeAlignment
import DGamma.CP5O20ChronologyPairingSpike
import DGamma.CP5O20GlobalActivationHistorySpike
import Data.List.Elem
import Decidable.Equality

%default total
%unbound_implicits off

private
0 presentReductionTag : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {protocol : RegistrationProtocol key value world error} ->
  {initial, final : SystemState name key value world error} -> {original : Transitions initial final} ->
  {index : RegistrationIndexState name} -> {events : List (RegistrationEvent name key world error value)} ->
  (scan : O20NativeActivationScan ne 0 emptyRegistrationIndex original index events) ->
  (reduction : ClosingFreeReduction name key world error value protocol ne ke original) ->
  (event : RegistrationEvent name key world error value) -> Elem event events -> CatalogEntry protocol (eventComponent event)
presentReductionTag {ne} {protocol} scan reduction event present =
  case retainedInputSurvivesReduction scan reduction event present of
    (birth ** _) => case l3r9LocatedBirthDiscipline protocol ne birth (replayDiscipline (chainReplayCapital (reducedPremises reduction))) of
      (yielded, _) => MkCatalogEntry (yieldTag yielded) (catalogYieldsComponent yielded)

||| The fixed finite tag domain includes the authentic original and
||| closing-free cuts on *both* sides, normalized as a set in the reference
||| component's type. Choosing the other existence tape must not narrow
||| this domain to a reference-only singleton.
export
0 bilateralReductionBirthEntries : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {protocol : RegistrationProtocol key value world error} ->
  {initial, finalL, finalR : SystemState name key value world error} ->
  {left : Transitions initial finalL} -> {right : Transitions initial finalR} ->
  {inputs : SameOrchestrationModuloGenerated ne ke left right} ->
  (roster : GuardInputRoster ne ke left right inputs) -> NativeEpisodeInputs protocol inputs ->
  ClosingFreeReduction name key world error value protocol ne ke left ->
  ClosingFreeReduction name key world error value protocol ne ke right ->
  (event : RegistrationEvent name key world error value) -> Elem event (rightChronology (retainedBirthChronologies roster)) ->
  List (CatalogEntry protocol (eventComponent event))
bilateralReductionBirthEntries {protocol} roster cap left right event present =
  case o20ChronologyRightCovered (chronologyPairing (retainedBirthChronologies roster)) event present of
    (mirror ** (there, matched)) => canonicalEntries (canonicalCatalogue
      (matchedCatalogEntries cap roster event present ++
        [replace {p = CatalogEntry protocol} (matchedComponent matched)
          (presentReductionTag (leftChronologyScan (retainedBirthChronologies roster)) left mirror there),
         presentReductionTag (rightChronologyScan (retainedBirthChronologies roster)) right event present]))

export
0 bilateralReductionCatalogue : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> {ke : DecEq key} -> {protocol : RegistrationProtocol key value world error} ->
  {initial, finalL, finalR : SystemState name key value world error} ->
  {left : Transitions initial finalL} -> {right : Transitions initial finalR} ->
  {inputs : SameOrchestrationModuloGenerated ne ke left right} ->
  (roster : CommonGuardRoster inputs) -> NativeEpisodeInputs protocol inputs ->
  ClosingFreeReduction name key world error value protocol ne ke left ->
  ClosingFreeReduction name key world error value protocol ne ke right ->
  WordCatalogEntries protocol (map slotAction (commonGuardSlots ne roster))
bilateralReductionCatalogue ne roster cap left right = commonGuardCatalogFromBirths ne roster
  (bilateralReductionBirthEntries (orchestrationSlots roster) cap left right)

export
0 reductionBirthTagReadback : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {protocol : RegistrationProtocol key value world error} ->
  {initial, final : SystemState name key value world error} -> {original : Transitions initial final} ->
  {index : RegistrationIndexState name} -> {events : List (RegistrationEvent name key world error value)} ->
  (scan : O20NativeActivationScan ne 0 emptyRegistrationIndex original index events) ->
  (reduction : ClosingFreeReduction name key world error value protocol ne ke original) ->
  (event : RegistrationEvent name key world error value) -> (member : Elem event events) ->
  (birth : LocatedGeneratedRegistration (eventChild event) (eventParent event) (eventComponent event) (reducedTrace reduction) **
    catalogTag (presentReductionTag scan reduction event member) =
      yieldTag (fst (l3r9LocatedBirthDiscipline protocol ne birth (replayDiscipline (chainReplayCapital (reducedPremises reduction))))))
reductionBirthTagReadback {ne} {protocol} scan reduction event member with (retainedInputSurvivesReduction scan reduction event member)
  reductionBirthTagReadback {ne} {protocol} scan reduction event member | (birth ** _) with
      (l3r9LocatedBirthDiscipline protocol ne birth (replayDiscipline (chainReplayCapital (reducedPremises reduction)))) proof observed
    reductionBirthTagReadback {ne} {protocol} scan reduction event member | (birth ** _) | (yielded, retired) = (birth ** sym (cong (yieldTag . fst) observed))

export
0 presentReductionTagUnique : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {protocol : RegistrationProtocol key value world error} ->
  {initial, final : SystemState name key value world error} -> {original : Transitions initial final} ->
  {indexA, indexB : RegistrationIndexState name} -> {eventsA, eventsB : List (RegistrationEvent name key world error value)} ->
  (scanA : O20NativeActivationScan ne 0 emptyRegistrationIndex original indexA eventsA) ->
  (scanB : O20NativeActivationScan ne 0 emptyRegistrationIndex original indexB eventsB) ->
  (reduction : ClosingFreeReduction name key world error value protocol ne ke original) ->
  UniqueRawNameInsertions name key world error value ne ke original ->
  (event : RegistrationEvent name key world error value) -> (atA : Elem event eventsA) -> (atB : Elem event eventsB) ->
  presentReductionTag scanA reduction event atA = presentReductionTag scanB reduction event atB
presentReductionTagUnique {name} {key} {world} {error} {value} {ne} {ke} {protocol} scanA scanB reduction unique event atA atB =
  case (reductionBirthTagReadback scanA reduction event atA, reductionBirthTagReadback scanB reduction event atB) of
    ((birthA ** tagA), (birthB ** tagB)) => catalogEntryByTag _ _ (trans tagA (trans
      (compare birthA (registrationBefore birthB) (nativeBirthCutUnique
        (uniqueInsertionsAfterReduction name key world error value ne ke protocol reduction unique) birthA birthB)
        (fst (l3r9LocatedBirthDiscipline protocol ne birthB (replayDiscipline (chainReplayCapital (reducedPremises reduction)))))) (sym tagB)))
  where
    0 compare : (birthA : LocatedGeneratedRegistration (eventChild event) (eventParent event) (eventComponent event) (reducedTrace reduction)) ->
      (cut : SystemState name key value world error) -> registrationBefore birthA = cut ->
      (y : ParentRegistrationYield protocol ne (eventParent event) (eventComponent event) cut) ->
      yieldTag (fst (l3r9LocatedBirthDiscipline protocol ne birthA (replayDiscipline (chainReplayCapital (reducedPremises reduction))))) = yieldTag y
    compare birth _ Refl y = nativeYieldTagUnique
      (fst (l3r9LocatedBirthDiscipline protocol ne birth (replayDiscipline (chainReplayCapital (reducedPremises reduction))))) y

private
0 castTag : {key, world, error : Type} -> {value : key -> Type} -> {protocol : RegistrationProtocol key value world error} ->
  {a, b : Component key value world error} -> (same : a = b) -> (entry : CatalogEntry protocol a) ->
  catalogTag (replace {p = CatalogEntry protocol} same entry) = catalogTag entry
castTag Refl _ = Refl

private
0 matchedLeftIdentity : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {initial, finalL, finalR : SystemState name key value world error} ->
  {left : Transitions initial finalL} -> {right : Transitions initial finalR} -> {inputs : SameOrchestrationModuloGenerated ne ke left right} ->
  (roster : GuardInputRoster ne ke left right inputs) -> UniqueRawNameInsertions name key world error value ne ke left ->
  (a, b, sameRight : RegistrationEvent name key world error value) ->
  Elem a (leftChronology (retainedBirthChronologies roster)) -> Elem b (leftChronology (retainedBirthChronologies roster)) ->
  RegistrationEventMatch (generatedGenerationBijection inputs) a sameRight ->
  RegistrationEventMatch (generatedGenerationBijection inputs) b sameRight -> a = b
matchedLeftIdentity {inputs} roster unique a b sameRight pa pb pairA pairB = sameNamedRetainedEvent scanned unique a b pa pb
  (trans (sym (eventStampOwnsChild scanned a pa)) (trans (cong generationName
    (trans (sym (generationLeftInverse rho (eventChildGeneration a))) (trans
      (cong (generationBackward rho) (trans (matchedChildGeneration pairA) (sym (matchedChildGeneration pairB))))
      (generationLeftInverse rho (eventChildGeneration b))))) (eventStampOwnsChild scanned b pb)))
  where
    0 rho : RegistrationGenerationBijection name
    rho = generatedGenerationBijection inputs

    0 scanned : O20NativeActivationScan ne 0 emptyRegistrationIndex left (leftFinalIndex (generatedRegistrationTree inputs))
      (leftChronology (retainedBirthChronologies roster))
    scanned = leftChronologyScan (retainedBirthChronologies roster)

public export
0 originalEventTag : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {protocol : RegistrationProtocol key value world error} ->
  {initial, final : SystemState name key value world error} -> {trace : Transitions initial final} ->
  {index : RegistrationIndexState name} -> {events : List (RegistrationEvent name key world error value)} ->
  ReplayInvariantBundle name key world error value protocol ne ke trace ->
  (scan : O20NativeActivationScan ne 0 emptyRegistrationIndex trace index events) ->
  (event : RegistrationEvent name key world error value) -> Elem event events -> Nat
originalEventTag replay scan event at = catalogTag (catalogEntryAtRetainedBirth (replayDiscipline replay) (l3r22LocateRetainedCut scan event at))

private
0 matchedOriginalTagReadback : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {protocol : RegistrationProtocol key value world error} ->
  {initial, finalL, finalR : SystemState name key value world error} ->
  {left : Transitions initial finalL} -> {right : Transitions initial finalR} -> {inputs : SameOrchestrationModuloGenerated ne ke left right} ->
  (roster : GuardInputRoster ne ke left right inputs) -> (cap : NativeEpisodeInputs protocol inputs) ->
  (evL, evR : RegistrationEvent name key world error value) -> (atL : Elem evL (leftChronology (retainedBirthChronologies roster))) ->
  (atR : Elem evR (rightChronology (retainedBirthChronologies roster))) -> RegistrationEventMatch (generatedGenerationBijection inputs) evL evR ->
  map catalogTag (matchedCatalogEntries cap roster evR atR) =
  [originalEventTag (nativeLeftReplay cap) (leftChronologyScan (retainedBirthChronologies roster)) evL atL,
   originalEventTag (nativeRightReplay cap) (rightChronologyScan (retainedBirthChronologies roster)) evR atR]
matchedOriginalTagReadback {name} {key} {world} {error} {value} {ne} {ke} {protocol} {left} {right} {inputs} roster cap evL evR atL atR match =
  trans (cong (map catalogTag) (matchedCatalogReadsCuts cap roster evR atR))
    (read (rightGuardBirthAt roster evR atR) (rightGuardBirthPeerMember roster evR atR))
  where
    0 read : (packet : (peer : RegistrationEvent name key world error value **
      (L3R22RetainedCut ne left peer, L3R22RetainedCut ne right evR, RegistrationEventMatch (generatedGenerationBijection inputs) peer evR))) ->
      Elem (fst packet) (leftChronology (retainedBirthChronologies roster)) ->
      map catalogTag (entriesOfMatchedCut cap packet) =
      [originalEventTag (nativeLeftReplay cap) (leftChronologyScan (retainedBirthChronologies roster)) evL atL,
       originalEventTag (nativeRightReplay cap) (rightChronologyScan (retainedBirthChronologies roster)) evR atR]
    read (peer ** (l, r, paired)) present = cong2 (::)
      (trans (castTag (matchedComponent paired) (catalogEntryAtRetainedBirth (replayDiscipline (nativeLeftReplay cap)) l))
        (leftTag peer l (matchedLeftIdentity roster (nativeLeftUnique cap) peer evL evR present atL paired match)))
      (cong (\n => [n]) (cong catalogTag (retainedCatalogEntryUnique (replayDiscipline (nativeRightReplay cap)) (replayDiscipline (nativeRightReplay cap))
        r (l3r22LocateRetainedCut (rightChronologyScan (retainedBirthChronologies roster)) evR atR))))
      where
        0 leftTag : (event : RegistrationEvent name key world error value) -> (actual : L3R22RetainedCut ne left event) -> event = evL ->
          catalogTag (catalogEntryAtRetainedBirth (replayDiscipline (nativeLeftReplay cap)) actual) =
          originalEventTag (nativeLeftReplay cap) (leftChronologyScan (retainedBirthChronologies roster)) evL atL
        leftTag _ actual Refl = cong catalogTag (retainedCatalogEntryUnique (replayDiscipline (nativeLeftReplay cap)) (replayDiscipline (nativeLeftReplay cap))
          actual (l3r22LocateRetainedCut (leftChronologyScan (retainedBirthChronologies roster)) evL atL))

public export
0 reducedEventTag : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {protocol : RegistrationProtocol key value world error} ->
  {initial, final : SystemState name key value world error} -> {trace : Transitions initial final} ->
  {index : RegistrationIndexState name} -> {events : List (RegistrationEvent name key world error value)} ->
  O20NativeActivationScan ne 0 emptyRegistrationIndex trace index events ->
  ClosingFreeReduction name key world error value protocol ne ke trace ->
  (event : RegistrationEvent name key world error value) -> Elem event events -> Nat
reducedEventTag scanned reduced event actual = catalogTag (presentReductionTag scanned reduced event actual)

public export
0 bilateralTagWord : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {protocol : RegistrationProtocol key value world error} ->
  {initial, finalL, finalR : SystemState name key value world error} ->
  {left : Transitions initial finalL} -> {right : Transitions initial finalR} -> {inputs : SameOrchestrationModuloGenerated ne ke left right} ->
  (roster : GuardInputRoster ne ke left right inputs) -> NativeEpisodeInputs protocol inputs ->
  ClosingFreeReduction name key world error value protocol ne ke left ->
  ClosingFreeReduction name key world error value protocol ne ke right ->
  (evL, evR : RegistrationEvent name key world error value) ->
  Elem evL (leftChronology (retainedBirthChronologies roster)) -> Elem evR (rightChronology (retainedBirthChronologies roster)) -> List Nat
bilateralTagWord roster cap redL redR evL evR atL atR =
  [originalEventTag (nativeLeftReplay cap) (leftChronologyScan (retainedBirthChronologies roster)) evL atL,
   originalEventTag (nativeRightReplay cap) (rightChronologyScan (retainedBirthChronologies roster)) evR atR,
   reducedEventTag (leftChronologyScan (retainedBirthChronologies roster)) redL evL atL,
   reducedEventTag (rightChronologyScan (retainedBirthChronologies roster)) redR evR atR]

private
0 tagAppend : {a, b : Type} -> (f : a -> b) -> (xs, ys : List a) -> map f (xs ++ ys) = map f xs ++ map f ys
tagAppend f [] ys = Refl
tagAppend f (head :: rest) ys = cong (f head ::) (tagAppend f rest ys)

||| Read the precise permits at a matched row. The word of four native
||| witnesses may repeat a tag; the actual catalogue treats it as a set.
export
0 bilateralBirthTagReadback : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {protocol : RegistrationProtocol key value world error} ->
  {initial, finalL, finalR : SystemState name key value world error} ->
  {left : Transitions initial finalL} -> {right : Transitions initial finalR} -> {inputs : SameOrchestrationModuloGenerated ne ke left right} ->
  (roster : GuardInputRoster ne ke left right inputs) -> (cap : NativeEpisodeInputs protocol inputs) ->
  (redL : ClosingFreeReduction name key world error value protocol ne ke left) ->
  (redR : ClosingFreeReduction name key world error value protocol ne ke right) ->
  (evL, evR : RegistrationEvent name key world error value) ->
  (atL : Elem evL (leftChronology (retainedBirthChronologies roster))) -> (atR : Elem evR (rightChronology (retainedBirthChronologies roster))) ->
  RegistrationEventMatch (generatedGenerationBijection inputs) evL evR -> (tag : Nat) ->
  (HasCatalogueTag tag (bilateralReductionBirthEntries roster cap redL redR evR atR) -> Elem tag (bilateralTagWord roster cap redL redR evL evR atL atR),
   Elem tag (bilateralTagWord roster cap redL redR evL evR atL atR) -> HasCatalogueTag tag (bilateralReductionBirthEntries roster cap redL redR evR atR))
bilateralBirthTagReadback {name} {key} {world} {error} {value} {protocol} roster cap redL redR evL evR atL atR matched tag with
    (o20ChronologyRightCovered (chronologyPairing (retainedBirthChronologies roster)) evR atR)
  bilateralBirthTagReadback {name} {key} {world} {error} {value} {protocol} roster cap redL redR evL evR atL atR matched tag |
      (mirror ** (there, matchedHere)) = convert mirror there matchedHere
    where
      0 convert : (mirror : RegistrationEvent name key world error value) -> (there : Elem mirror (leftChronology (retainedBirthChronologies roster))) ->
        (matchedHere : RegistrationEventMatch (generatedGenerationBijection inputs) mirror evR) ->
        (HasCatalogueTag tag (canonicalEntries (canonicalCatalogue (matchedCatalogEntries cap roster evR atR ++
          [replace {p = CatalogEntry protocol} (matchedComponent matchedHere)
            (presentReductionTag (leftChronologyScan (retainedBirthChronologies roster)) redL mirror there),
           presentReductionTag (rightChronologyScan (retainedBirthChronologies roster)) redR evR atR]))) ->
            Elem tag (bilateralTagWord roster cap redL redR evL evR atL atR),
         Elem tag (bilateralTagWord roster cap redL redR evL evR atL atR) ->
          HasCatalogueTag tag (canonicalEntries (canonicalCatalogue (matchedCatalogEntries cap roster evR atR ++
          [replace {p = CatalogEntry protocol} (matchedComponent matchedHere)
            (presentReductionTag (leftChronologyScan (retainedBirthChronologies roster)) redL mirror there),
           presentReductionTag (rightChronologyScan (retainedBirthChronologies roster)) redR evR atR]))))
      convert mirror there matchedHere = (\seen => replace {p = Elem tag} rawTags (snd (sameTags (canonicalCatalogue raw) tag) seen),
        \seen => fst (sameTags (canonicalCatalogue raw) tag) (replace {p = Elem tag} (sym rawTags) seen))
        where
          0 actualR : CatalogEntry protocol (eventComponent evR)
          actualR = presentReductionTag (rightChronologyScan (retainedBirthChronologies roster)) redR evR atR

          0 actualL : CatalogEntry protocol (eventComponent mirror)
          actualL = presentReductionTag (leftChronologyScan (retainedBirthChronologies roster)) redL mirror there

          0 moveL : CatalogEntry protocol (eventComponent evR)
          moveL = replace {p = CatalogEntry protocol} (matchedComponent matchedHere) actualL

          0 raw : List (CatalogEntry protocol (eventComponent evR))
          raw = matchedCatalogEntries cap roster evR atR ++ [moveL, actualR]

          0 sameLeft : mirror = evL
          sameLeft = matchedLeftIdentity roster (nativeLeftUnique cap) mirror evL evR there atL matchedHere matched

          0 reductionTagAgrees : (original : RegistrationEvent name key world error value) ->
            (whereAt : Elem original (leftChronology (retainedBirthChronologies roster))) -> original = evL ->
            reducedEventTag (leftChronologyScan (retainedBirthChronologies roster)) redL original whereAt =
            reducedEventTag (leftChronologyScan (retainedBirthChronologies roster)) redL evL atL
          reductionTagAgrees _ whereAt Refl = cong catalogTag (presentReductionTagUnique
            (leftChronologyScan (retainedBirthChronologies roster)) (leftChronologyScan (retainedBirthChronologies roster)) redL
            (nativeLeftUnique cap) evL whereAt atL)

          0 rawTags : map catalogTag raw = bilateralTagWord roster cap redL redR evL evR atL atR
          rawTags = trans (tagAppend catalogTag (matchedCatalogEntries cap roster evR atR) [moveL, actualR])
            (cong2 (++) (matchedOriginalTagReadback roster cap evL evR atL atR matched)
              (cong (\key => [key, catalogTag actualR]) (trans (castTag (matchedComponent matchedHere) actualL) (reductionTagAgrees mirror there sameLeft))))

export
0 bilateralBirthEntriesSorted : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {protocol : RegistrationProtocol key value world error} ->
  {initial, finalL, finalR : SystemState name key value world error} ->
  {left : Transitions initial finalL} -> {right : Transitions initial finalR} -> {inputs : SameOrchestrationModuloGenerated ne ke left right} ->
  (roster : GuardInputRoster ne ke left right inputs) -> (cap : NativeEpisodeInputs protocol inputs) ->
  (redL : ClosingFreeReduction name key world error value protocol ne ke left) ->
  (redR : ClosingFreeReduction name key world error value protocol ne ke right) ->
  (event : RegistrationEvent name key world error value) -> (member : Elem event (rightChronology (retainedBirthChronologies roster))) ->
  AscendingCatalogue (bilateralReductionBirthEntries roster cap redL redR event member)
bilateralBirthEntriesSorted {protocol} roster cap redL redR event member with
    (o20ChronologyRightCovered (chronologyPairing (retainedBirthChronologies roster)) event member)
  bilateralBirthEntriesSorted {protocol} roster cap redL redR event member | (mirror ** (there, matched)) = ascendingEntries (canonicalCatalogue
    (matchedCatalogEntries cap roster event member ++
        [replace {p = CatalogEntry protocol} (matchedComponent matched)
          (presentReductionTag (leftChronologyScan (retainedBirthChronologies roster)) redL mirror there),
         presentReductionTag (rightChronologyScan (retainedBirthChronologies roster)) redR event member]))

export
0 originalEventTagUnique : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {protocol : RegistrationProtocol key value world error} ->
  {initial, final : SystemState name key value world error} -> {original : Transitions initial final} ->
  {indexA, indexB : RegistrationIndexState name} -> {eventsA, eventsB : List (RegistrationEvent name key world error value)} ->
  (scanA : O20NativeActivationScan ne 0 emptyRegistrationIndex original indexA eventsA) ->
  (scanB : O20NativeActivationScan ne 0 emptyRegistrationIndex original indexB eventsB) ->
  (replayA, replayB : ReplayInvariantBundle name key world error value protocol ne ke original) ->
  (event : RegistrationEvent name key world error value) -> (atA : Elem event eventsA) -> (atB : Elem event eventsB) ->
  originalEventTag replayA scanA event atA = originalEventTag replayB scanB event atB
originalEventTagUnique scanA scanB replayA replayB event atA atB = cong catalogTag
  (retainedCatalogEntryUnique (replayDiscipline replayA) (replayDiscipline replayB)
    (l3r22LocateRetainedCut scanA event atA) (l3r22LocateRetainedCut scanB event atB))

export
0 reducedEventTagUnique : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {protocol : RegistrationProtocol key value world error} ->
  {initial, final : SystemState name key value world error} -> {original : Transitions initial final} ->
  {indexA, indexB : RegistrationIndexState name} -> {eventsA, eventsB : List (RegistrationEvent name key world error value)} ->
  (scanA : O20NativeActivationScan ne 0 emptyRegistrationIndex original indexA eventsA) ->
  (scanB : O20NativeActivationScan ne 0 emptyRegistrationIndex original indexB eventsB) ->
  (reduction : ClosingFreeReduction name key world error value protocol ne ke original) ->
  UniqueRawNameInsertions name key world error value ne ke original ->
  (event : RegistrationEvent name key world error value) -> (atA : Elem event eventsA) -> (atB : Elem event eventsB) ->
  reducedEventTag scanA reduction event atA = reducedEventTag scanB reduction event atB
reducedEventTagUnique scanA scanB reduction unique event atA atB =
  cong catalogTag (presentReductionTagUnique scanA scanB reduction unique event atA atB)

export
0 bilateralCatalogueDefinition : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> {ke : DecEq key} -> {protocol : RegistrationProtocol key value world error} ->
  {initial, finalL, finalR : SystemState name key value world error} ->
  {left : Transitions initial finalL} -> {right : Transitions initial finalR} -> {inputs : SameOrchestrationModuloGenerated ne ke left right} ->
  (roster : CommonGuardRoster inputs) -> (cap : NativeEpisodeInputs protocol inputs) ->
  (redL : ClosingFreeReduction name key world error value protocol ne ke left) ->
  (redR : ClosingFreeReduction name key world error value protocol ne ke right) ->
  bilateralReductionCatalogue ne roster cap redL redR = commonGuardCatalogFromBirths ne roster
    (bilateralReductionBirthEntries (orchestrationSlots roster) cap redL redR)
bilateralCatalogueDefinition ne roster cap redL redR = Refl

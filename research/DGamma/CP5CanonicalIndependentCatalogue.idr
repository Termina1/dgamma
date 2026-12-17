module DGamma.CP5CanonicalIndependentCatalogue

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5CanonicalBilateralCatalogue
import DGamma.CP5CanonicalBilateralApproval
import DGamma.CP5CanonicalClassAlphabet
import DGamma.CP5CanonicalIndependentCells
import DGamma.CP5CanonicalIndependentNames
import DGamma.CP5CanonicalLogicalSites
import DGamma.CP5CanonicalOccurrenceRoster
import DGamma.CP5CanonicalStableRenaming
import DGamma.CP5CanonicalStableScope
import DGamma.CP5CanonicalWordTransport
import DGamma.Metatheory
import DGamma.CP5CanonicalCatalogueTagSet
import DGamma.CP5CanonicalCursor
import DGamma.CP5CanonicalIndependentInventory
import DGamma.CP5CanonicalRetainedInputs
import DGamma.CP5CanonicalReverseInputs
import DGamma.CP5ConfluenceDeletionChainSpike
import DGamma.CP5NativeEpisodeAlignment
import DGamma.CP5O20ChronologyPairingSpike
import Data.List.Elem
import Decidable.Equality

%default total
%unbound_implicits off

private
0 flipFour : {a : Type} -> {x, a1, a2, a3, a4 : a} -> Elem x [a1, a2, a3, a4] -> Elem x [a2, a1, a4, a3]
flipFour Here = There Here
flipFour (There Here) = Here
flipFour (There (There Here)) = There (There (There Here))
flipFour (There (There (There Here))) = There (There Here)
flipFour (There (There (There (There no)))) = void (uninhabited no)

private
0 transportedTag : {key, world, error : Type} -> {value : key -> Type} -> {protocol : RegistrationProtocol key value world error} ->
  {a, b : Component key value world error} -> (same : a = b) -> (raw : List (CatalogEntry protocol a)) ->
  map catalogTag (replace {p = List . CatalogEntry protocol} same raw) = map catalogTag raw
transportedTag Refl raw = Refl

private
0 transportedSorted : {key, world, error : Type} -> {value : key -> Type} -> {protocol : RegistrationProtocol key value world error} ->
  {a, b : Component key value world error} -> (same : a = b) -> (raw : List (CatalogEntry protocol a)) ->
  AscendingCatalogue raw -> AscendingCatalogue (replace {p = List . CatalogEntry protocol} same raw)
transportedSorted Refl raw sorted = sorted

||| All four native catalogue observations are accessed independently in
||| either layout. Reversing the reference merely exchanges the two
||| original and the two reduced cuts, with no tag dropped or added.
export
0 independentBirthCatalogue : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {protocol : RegistrationProtocol key value world error} ->
  {initial, finalL, finalR : SystemState name key value world error} ->
  {left : Transitions initial finalL} -> {right : Transitions initial finalR} ->
  (inputs : SameOrchestrationModuloGenerated ne ke left right) -> (cap : NativeEpisodeInputs protocol inputs) ->
  (rl : GuardInputRoster ne ke right left (reverseOrchestrationInputs inputs)) -> (rr : GuardInputRoster ne ke left right inputs) ->
  (redL : ClosingFreeReduction name key world error value protocol ne ke left) ->
  (redR : ClosingFreeReduction name key world error value protocol ne ke right) ->
  (evL, evR : RegistrationEvent name key world error value) ->
  (atL : Elem evL (rightChronology (retainedBirthChronologies rl))) -> (atR : Elem evR (rightChronology (retainedBirthChronologies rr))) ->
  (recordMatch : RegistrationEventMatch (generatedGenerationBijection inputs) evL evR) ->
  replace {p = List . CatalogEntry protocol} (matchedComponent recordMatch)
    (bilateralReductionBirthEntries rl (reverseEpisodeInputs inputs cap) redR redL evL atL) =
    bilateralReductionBirthEntries rr cap redL redR evR atR
independentBirthCatalogue {name} {key} {world} {error} {value} {ne} {ke} {protocol} inputs cap rl rr redL redR evL evR atL atR recordMatch =
  ascendingCatalogueSameTags (replace {p = List . CatalogEntry protocol} (matchedComponent recordMatch) lEntries) rEntries
    (transportedSorted (matchedComponent recordMatch) lEntries (bilateralBirthEntriesSorted rl (reverseEpisodeInputs inputs cap) redR redL evL atL))
    (bilateralBirthEntriesSorted rr cap redL redR evR atR) bothWays
  where
    0 leftAtR : Elem evL (leftChronology (retainedBirthChronologies rr))
    leftAtR = replace {p = Elem evL}
      (nativeActivationScanWordUnique (rightChronologyScan (retainedBirthChronologies rl)) (leftChronologyScan (retainedBirthChronologies rr))) atL

    0 rightAtL : Elem evR (leftChronology (retainedBirthChronologies rl))
    rightAtL = replace {p = Elem evR}
      (nativeActivationScanWordUnique (rightChronologyScan (retainedBirthChronologies rr)) (leftChronologyScan (retainedBirthChronologies rl))) atR

    0 lEntries : List (CatalogEntry protocol (eventComponent evL))
    lEntries = bilateralReductionBirthEntries rl (reverseEpisodeInputs inputs cap) redR redL evL atL

    0 rEntries : List (CatalogEntry protocol (eventComponent evR))
    rEntries = bilateralReductionBirthEntries rr cap redL redR evR atR

    0 swapReadback : bilateralTagWord rl (reverseEpisodeInputs inputs cap) redR redL evR evL rightAtL atL =
      [originalEventTag (nativeRightReplay cap) (rightChronologyScan (retainedBirthChronologies rr)) evR atR,
       originalEventTag (nativeLeftReplay cap) (leftChronologyScan (retainedBirthChronologies rr)) evL leftAtR,
       reducedEventTag (rightChronologyScan (retainedBirthChronologies rr)) redR evR atR,
       reducedEventTag (leftChronologyScan (retainedBirthChronologies rr)) redL evL leftAtR]
    swapReadback = cong2 (::)
      (originalEventTagUnique (leftChronologyScan (retainedBirthChronologies rl)) (rightChronologyScan (retainedBirthChronologies rr))
        (nativeLeftReplay (reverseEpisodeInputs inputs cap)) (nativeRightReplay cap) evR rightAtL atR)
      (cong2 (::)
        (originalEventTagUnique (rightChronologyScan (retainedBirthChronologies rl)) (leftChronologyScan (retainedBirthChronologies rr))
          (nativeRightReplay (reverseEpisodeInputs inputs cap)) (nativeLeftReplay cap) evL atL leftAtR)
        (cong2 (::) (reducedEventTagUnique (leftChronologyScan (retainedBirthChronologies rl)) (rightChronologyScan (retainedBirthChronologies rr))
          redR (nativeRightUnique cap) evR rightAtL atR)
          (cong (\key => [key]) (reducedEventTagUnique (rightChronologyScan (retainedBirthChronologies rl)) (leftChronologyScan (retainedBirthChronologies rr))
            redL (nativeLeftUnique cap) evL atL leftAtR))))

    0 leftReads : (tag : Nat) -> (HasCatalogueTag tag lEntries -> Elem tag (bilateralTagWord rl (reverseEpisodeInputs inputs cap) redR redL evR evL rightAtL atL),
      Elem tag (bilateralTagWord rl (reverseEpisodeInputs inputs cap) redR redL evR evL rightAtL atL) -> HasCatalogueTag tag lEntries)
    leftReads tag = bilateralBirthTagReadback rl (reverseEpisodeInputs inputs cap) redR redL evR evL rightAtL atL
      (reverseMatchedRegistration inputs recordMatch) tag

    0 rightReads : (tag : Nat) -> (HasCatalogueTag tag rEntries -> Elem tag (bilateralTagWord rr cap redL redR evL evR leftAtR atR),
      Elem tag (bilateralTagWord rr cap redL redR evL evR leftAtR atR) -> HasCatalogueTag tag rEntries)
    rightReads tag = bilateralBirthTagReadback rr cap redL redR evL evR leftAtR atR recordMatch tag

    0 bothWays : (tag : Nat) ->
      (HasCatalogueTag tag (replace {p = List . CatalogEntry protocol} (matchedComponent recordMatch) lEntries) -> HasCatalogueTag tag rEntries,
       HasCatalogueTag tag rEntries -> HasCatalogueTag tag (replace {p = List . CatalogEntry protocol} (matchedComponent recordMatch) lEntries))
    bothWays tag = (\at => snd (rightReads tag) (flipFour (replace {p = Elem tag} swapReadback
        (fst (leftReads tag) (replace {p = Elem tag} (transportedTag (matchedComponent recordMatch) lEntries) at)))),
      \at => replace {p = Elem tag} (sym (transportedTag (matchedComponent recordMatch) lEntries))
        (snd (leftReads tag) (replace {p = Elem tag} (sym swapReadback) (flipFour (fst (rightReads tag) at)))))

private
0 joinedRetainedEvent : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {protocol : RegistrationProtocol key value world error} ->
  {initial, finalL, finalR : SystemState name key value world error} ->
  {left : Transitions initial finalL} -> {right : Transitions initial finalR} -> {inputs : SameOrchestrationModuloGenerated ne ke left right} ->
  (rosterL : CommonGuardRoster (reverseOrchestrationInputs inputs)) -> (rosterR : CommonGuardRoster inputs) ->
  (cap : NativeEpisodeInputs protocol inputs) -> (tapeMap : StableTapeRenaming inputs (retainedBirthChronologies (orchestrationSlots rosterR))) ->
  (evL, evR : RegistrationEvent name key world error value) ->
  Elem evL (rightChronology (retainedBirthChronologies (orchestrationSlots rosterL))) ->
  Elem evR (rightChronology (retainedBirthChronologies (orchestrationSlots rosterR))) ->
  renameForward (tapeNameBijection tapeMap) (eventChild evL) = eventChild evR ->
  RegistrationEventMatch (generatedGenerationBijection inputs) evL evR
joinedRetainedEvent {name} {key} {world} {error} {value} {ne} {left} {right} {inputs} rosterL rosterR cap tapeMap evL evR atL atR ownerEq =
  case o20ChronologyLeftCovered (chronologyPairing joined) evL coverL of
    (mirror ** (member, related)) => replace {p = RegistrationEventMatch (generatedGenerationBijection inputs) evL}
      (sameNamedRetainedEvent (rightChronologyScan joined) (nativeRightUnique cap) mirror evR member atR
        (trans (sym (matchedName mirror member related)) ownerEq)) related
  where
    0 joined : O20PairedNativeChronologies name key world error value ne (generatedGenerationBijection inputs) left right
      (leftFinalIndex (generatedRegistrationTree inputs)) (rightFinalIndex (generatedRegistrationTree inputs))
    joined = retainedBirthChronologies (orchestrationSlots rosterR)

    0 coverL : Elem evL (leftChronology joined)
    coverL = replace {p = Elem evL} (nativeActivationScanWordUnique
      (rightChronologyScan (retainedBirthChronologies (orchestrationSlots rosterL))) (leftChronologyScan joined)) atL

    0 matchedName : (mirror : RegistrationEvent name key world error value) -> Elem mirror (rightChronology joined) ->
      RegistrationEventMatch (generatedGenerationBijection inputs) evL mirror ->
      renameForward (tapeNameBijection tapeMap) (eventChild evL) = eventChild mirror
    matchedName mirror member related = trans
      (cong (renameForward (tapeNameBijection tapeMap)) (sym (eventStampOwnsChild (leftChronologyScan joined) evL coverL)))
      (trans (tapeBirthMapped tapeMap (eventChildGeneration evL) (Right (stampOccurs coverL)))
        (trans (cong generationName (matchedChildGeneration related)) (eventStampOwnsChild (rightChronologyScan joined) mirror member)))

public export
0 renameCatalogueCell : {name, key, world, error : Type} -> {value : key -> Type} -> {protocol : RegistrationProtocol key value world error} ->
  NameBijection name -> PackedCatalogueCell name protocol -> PackedCatalogueCell name protocol
renameCatalogueCell {protocol} chi (action ** permits) = (renamedGuardAction chi action ** renamedActionCatalogue {protocol} chi action permits)

private
0 renameChildCells : {name, key, world, error : Type} -> {value : key -> Type} -> {protocol : RegistrationProtocol key value world error} ->
  (chi : NameBijection name) -> (actorL, actorR, parentL, parentR : name) ->
  (componentL, componentR : Component key value world error) ->
  (entriesL : List (CatalogEntry protocol componentL)) -> (entriesR : List (CatalogEntry protocol componentR)) ->
  renameForward chi actorL = actorR -> renameForward chi parentL = parentR -> (body : componentL = componentR) ->
  replace {p = List . CatalogEntry protocol} body entriesL = entriesR ->
  renameCatalogueCell {protocol} chi (OInsert actorL (ChildOf parentL) componentL ** entriesL) =
    (OInsert actorR (ChildOf parentR) componentR ** entriesR)
renameChildCells chi actorL actorR parentL parentR componentL _ entriesL entriesR names parent Refl entries =
  cong2 (\a, p => (OInsert a (ChildOf p) componentL ** entriesL)) names parent `trans`
    cong (\permits => (OInsert actorR (ChildOf parentR) componentL ** permits)) entries

private
0 packedTrivial : {name, key, world, error : Type} -> {value : key -> Type} -> {protocol : RegistrationProtocol key value world error} ->
  (chi : NameBijection name) -> (a, b : Action name key value world error) -> renamedGuardAction chi a = b ->
  (left : ActionCatalogEntries protocol a) -> (right : ActionCatalogEntries protocol b) ->
  Either (child : name ** parent : name ** component : Component key value world error ** a = OInsert child (ChildOf parent) component)
    (renameCatalogueCell {protocol} chi (a ** left) = (b ** right))
packedTrivial chi (OInsert n Root c) _ Refl () () = Right Refl
packedTrivial chi (OInsert n (ChildOf p) c) _ _ _ _ = Left (n ** p ** c ** Refl)
packedTrivial chi (ORetire n) _ Refl () () = Right Refl
packedTrivial chi (ORemove n) _ Refl () () = Right Refl
packedTrivial chi (LBegin n) _ Refl () () = Right Refl
packedTrivial chi (LAdvance n) _ Refl () () = Right Refl
packedTrivial chi (LDivert n) _ Refl () () = Right Refl
packedTrivial chi (LLeave n) _ Refl () () = Right Refl
packedTrivial chi (LUnload n) _ Refl () () = Right Refl

private
0 generatedLabelOwner : {name, key, world, error : Type} -> {value : key -> Type} ->
  {x, y, p, q : name} -> {a, b : Component key value world error} ->
  OInsert x (ChildOf p) a = OInsert y (ChildOf q) b -> x = y
generatedLabelOwner Refl = Refl

private
0 generatedLabelParent : {name, key, world, error : Type} -> {value : key -> Type} ->
  {x, y, p, q : name} -> {a, b : Component key value world error} ->
  OInsert x (ChildOf p) a = OInsert y (ChildOf q) b -> p = q
generatedLabelParent Refl = Refl

||| Equality covers every typed permit and its interpreted action, even for
||| child components catalogued at several distinct native cursor tags.
export
0 independentRosterMemberCells : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (protocol : RegistrationProtocol key value world error) ->
  {initial, finalL, finalR : SystemState name key value world error} ->
  (left : Transitions initial finalL) -> {right : Transitions initial finalR} ->
  (inputs : SameOrchestrationModuloGenerated ne ke left right) -> (cap : NativeEpisodeInputs protocol inputs) ->
  (rosterL : CommonGuardRoster (reverseOrchestrationInputs inputs)) -> (rosterR : CommonGuardRoster inputs) ->
  (redL : ClosingFreeReduction name key world error value protocol ne ke left) ->
  (redR : ClosingFreeReduction name key world error value protocol ne ke right) ->
  (tapeMap : StableTapeRenaming inputs (retainedBirthChronologies (orchestrationSlots rosterR))) ->
  {i : Nat} -> {row : GuardSlot name key world error value} -> {site : WordSite i (commonGuardSlots ne rosterL) row} ->
  (peer : LogicalSlotPeer ne (tapeNameBijection tapeMap) (commonGuardSlots ne rosterL) (commonGuardSlots ne rosterR) i row site) ->
  renameCatalogueCell {protocol} (tapeNameBijection tapeMap) (slotAction row ** catalogueAtMember {protocol} (commonGuardSlots ne rosterL)
    (bilateralReductionCatalogue ne rosterL (reverseEpisodeInputs inputs cap) redR redL) (siteInWord site)) =
  (slotAction (peerSlot peer) ** catalogueAtMember {protocol} (commonGuardSlots ne rosterR)
    (bilateralReductionCatalogue ne rosterR cap redL redR) (siteInWord (peerSite peer)))
independentRosterMemberCells {name} {key} {world} {error} {value} ne ke protocol left {right} inputs cap rosterL rosterR redL redR tapeMap {row} {site} peer =
  case packedTrivial {protocol} chi (slotAction row) (slotAction (peerSlot peer)) renamed permitL permitR of
    Right done => done
    Left (child ** parent ** component ** shape) => childCell child parent component shape
  where
    0 chi : NameBijection name
    chi = tapeNameBijection tapeMap

    0 renamed : renamedGuardAction chi (slotAction row) = slotAction (peerSlot peer)
    renamed = logicalPeerRenamesLabel ne ke protocol left inputs cap rosterL rosterR tapeMap peer

    0 permitL : ActionCatalogEntries protocol (slotAction row)
    permitL = catalogueAtMember {protocol} (commonGuardSlots ne rosterL)
      (bilateralReductionCatalogue ne rosterL (reverseEpisodeInputs inputs cap) redR redL) (siteInWord site)

    0 permitR : ActionCatalogEntries protocol (slotAction (peerSlot peer))
    permitR = catalogueAtMember {protocol} (commonGuardSlots ne rosterR)
      (bilateralReductionCatalogue ne rosterR cap redL redR) (siteInWord (peerSite peer))

    0 childCell : (child, parent : name) -> (component : Component key value world error) -> slotAction row = OInsert child (ChildOf parent) component ->
      renameCatalogueCell {protocol} chi (slotAction row ** permitL) = (slotAction (peerSlot peer) ** permitR)
    childCell child parent component shape = case rosterChildRole ne rosterL (siteInWord site) shape of
      (posL ** roleL) => case rosterChildRole ne rosterR (siteInWord (peerSite peer)) (trans (sym renamed) (cong (renamedGuardAction chi) shape)) of
        (posR ** roleR) => case bilateralBirthMemberCell ne rosterL (reverseEpisodeInputs inputs cap) redR redL (siteInWord site) parent posL roleL of
          (evL ** memberL ** cellL) => case bilateralBirthMemberCell ne rosterR cap redL redR (siteInWord (peerSite peer)) (renameForward chi parent) posR roleR of
            (evR ** memberR ** cellR) => trans (cong (renameCatalogueCell {protocol} chi) cellL)
              (trans (pairedBirth evL evR memberL memberR (trans (sym (cong (renamedGuardAction chi . DPair.fst) cellL))
                (trans renamed (cong DPair.fst cellR)))) (sym cellR))
      where
        0 pairedBirth : (evL, evR : RegistrationEvent name key world error value) ->
          (memberL : Elem evL (rightChronology (retainedBirthChronologies (orchestrationSlots rosterL)))) ->
          (memberR : Elem evR (rightChronology (retainedBirthChronologies (orchestrationSlots rosterR)))) ->
          renamedGuardAction chi (OInsert (eventChild evL) (ChildOf (eventParent evL)) (eventComponent evL)) =
            OInsert (eventChild evR) (ChildOf (eventParent evR)) (eventComponent evR) ->
          renameCatalogueCell {protocol} chi (OInsert (eventChild evL) (ChildOf (eventParent evL)) (eventComponent evL) **
            bilateralReductionBirthEntries (orchestrationSlots rosterL) (reverseEpisodeInputs inputs cap) redR redL evL memberL) =
          (OInsert (eventChild evR) (ChildOf (eventParent evR)) (eventComponent evR) **
            bilateralReductionBirthEntries (orchestrationSlots rosterR) cap redL redR evR memberR)
        pairedBirth evL evR memberL memberR labels = compare (joinedRetainedEvent rosterL rosterR cap tapeMap evL evR memberL memberR (generatedLabelOwner labels))
          where
            0 compare : RegistrationEventMatch (generatedGenerationBijection inputs) evL evR ->
              renameCatalogueCell {protocol} chi (OInsert (eventChild evL) (ChildOf (eventParent evL)) (eventComponent evL) **
                bilateralReductionBirthEntries (orchestrationSlots rosterL) (reverseEpisodeInputs inputs cap) redR redL evL memberL) =
              (OInsert (eventChild evR) (ChildOf (eventParent evR)) (eventComponent evR) **
                bilateralReductionBirthEntries (orchestrationSlots rosterR) cap redL redR evR memberR)
            compare matched = renameChildCells chi (eventChild evL) (eventChild evR) (eventParent evL) (eventParent evR)
              (eventComponent evL) (eventComponent evR) _ _ (generatedLabelOwner labels) (generatedLabelParent labels) (matchedComponent matched)
              (independentBirthCatalogue inputs cap (orchestrationSlots rosterL) (orchestrationSlots rosterR) redL redR evL evR memberL memberR matched)

module DGamma.CP5NativeEpisodeProjectedAlignment

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP3
import DGamma.CP5L3R48OriginalUndo
import DGamma.CP5L3R48OriginalUndoPair
import DGamma.CP5L3R61Forward
import DGamma.CP5L3R61Partition
import DGamma.CP5L3R62Inventory
import DGamma.CP5L3R64ActiveSelectionProgram
import DGamma.CP5L3R65ActiveRow
import DGamma.CP5NativeEndpointFrame
import DGamma.CP5NativeEpisodeAlignment
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5ConfluenceDeletionChainSpike
import DGamma.CP5ConfluenceCanonicalSortSpike
import DGamma.CP5GeneratedOrchestrationPaired
import DGamma.CP5UniqueRawNameInsertions
import DGamma.CP5L3R65ProgramLength
import Data.List
import Decidable.Equality
import DGamma.CP5L3R61Run
import DGamma.CP5L3R64CompareActiveSelections
import DGamma.CP5L3R64MappedProjectedCut
import DGamma.CP5L3R64UpdateMappedCut
import DGamma.CP5L3R65Ledger
import DGamma.CP5L3R65MemberPositive
import DGamma.CP5L3R65RecoverSelections
import Data.List.Elem
import DGamma.Core
import DGamma.CP5L3R61GroupActor
import DGamma.CP5L3R63PartitionOwnMember
import DGamma.CP5L3R63QuietLetterAt
import DGamma.CP5L3R63ReadQuietLetter
import DGamma.CP5L3R65Cursor
import DGamma.CP5L3R65PeelLedger
import DGamma.CP5L3R62PartitionWord
import DGamma.CP5L3R65FinishCursor
import DGamma.CP5L3R65HeadPeelBound
import Data.Nat
import DGamma.CP5L3R63OriginalRetainedRun
import DGamma.CP5L3R64OriginMappedCut
import DGamma.CP5L3R65InitialLedger

%default total
%unbound_implicits off
%unbound_implicits off

||| Both literal original selections complete the same actual program.
||| This includes zero code positions; a nonempty selection on one side
||| alone is therefore impossible when both selections are complete.
0 nativePairedSelectionLength :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {initial, endL, endR : SystemState name key value world error} ->
  {tapeL : Transitions initial endL} -> {tapeR : Transitions initial endR} ->
  {inputs : SameOrchestrationModuloGenerated nameEq keyEq tapeL tapeR} ->
  {protocol : RegistrationProtocol key value world error} -> NativeEpisodeInputs protocol inputs ->
  (actor : name) -> {row : L3R65ActiveRow nameEq endL actor} ->
  L3R48OriginalUndoPair inputs actor (activeComponent row) (activeParent row) (activeBit row)
    (activeTable row) (activeUndo row) (activeView row) ->
  {originalL, chosenL, othersL : List (L3R61Forward tapeL)} ->
  {originalR, chosenR, othersR : List (L3R61Forward tapeR)} ->
  L3R62Inventory nameEq keyEq tapeL tapeL originalL -> L3R62Inventory nameEq keyEq tapeR tapeR originalR ->
  L3R61Partition actor originalL chosenL othersL ->
  L3R61Partition (renameForward (currentNameBijection (endpointRenaming inputs)) actor) originalR chosenR othersR ->
  length chosenL = length chosenR
nativePairedSelectionLength {nameEq} {keyEq} {inputs} cap actor pair inventoryL inventoryR partL partR =
  trans (l3r65ProgramLength (l3r64ActiveSelectionProgram nameEq keyEq actor (replayInitialEmpty (nativeLeftReplay cap)) (replayAligned (nativeLeftReplay cap))
    inventoryL partL (originalUndoLookup (leftOriginalUndo pair))))
    (sym (l3r65ProgramLength (l3r64ActiveSelectionProgram nameEq keyEq
      (renameForward (currentNameBijection (endpointRenaming inputs)) actor) (replayInitialEmpty (nativeLeftReplay cap)) (replayAligned (nativeRightReplay cap))
      inventoryR partR (originalUndoLookup (rightOriginalUndo pair)))))
%unbound_implicits off

||| Lift the selected residual blocks to their exact original subwords.
||| The mapped selection is also nonempty by literal program length;
||| R64 then compares the two defined grouped applications at this cut.
0 nativeComparePeel :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {initial, endL, endR : SystemState name key value world error} ->
  {tapeL : Transitions initial endL} -> {tapeR : Transitions initial endR} ->
  (inputs : SameOrchestrationModuloGenerated nameEq keyEq tapeL tapeR) ->
  {protocol : RegistrationProtocol key value world error} -> NativeEpisodeInputs protocol inputs ->
  (actor : name) -> L3R65ActiveRow nameEq endL actor ->
  {originalL, remainingL, selectedL, afterL : List (L3R61Forward tapeL)} ->
  {originalR, remainingR, selectedR, afterR : List (L3R61Forward tapeR)} ->
  {letter : L3R61Forward tapeL} -> Elem letter selectedL ->
  L3R62Inventory nameEq keyEq tapeL tapeL originalL -> L3R62Inventory nameEq keyEq tapeR tapeR originalR ->
  L3R65Ledger (currentNameBijection (endpointRenaming inputs)) originalL originalR remainingL remainingR ->
  L3R61Partition actor remainingL selectedL afterL ->
  L3R61Partition (renameForward (currentNameBijection (endpointRenaming inputs)) actor) remainingR selectedR afterR ->
  (inL, inR, outL, outR : EffectState name key value world) ->
  L3R61Run tapeL selectedL inL outL -> L3R61Run tapeR selectedR inR outR ->
  L3R64MappedProjectedCut (currentNameBijection (endpointRenaming inputs)) inL inR ->
  (Not (selectedR = []), L3R64MappedProjectedCut (currentNameBijection (endpointRenaming inputs)) outL outR)
nativeComparePeel {nameEq} inputs cap actor row member inventoryL inventoryR ledger partL partR inL inR outL outR runL runR prior =
  case l3r65RecoverSelections actor ledger partL partR (Left (\empty => l3r65MemberPositive member (cong length empty))) of
    (_ ** _ ** (beforeL, beforeR)) => case nativeActiveEpisodePair inputs (nativePaired cap) (nativeLeftUnique cap) (nativeRightUnique cap)
        (nativeLeftReplay cap) (nativeRightReplay cap) actor row of
      pair => case l3r64CompareActiveSelections actor pair (replayInitialEmpty (nativeLeftReplay cap)) (replayAligned (nativeLeftReplay cap)) (replayAligned (nativeRightReplay cap))
          (replayIndependent (nativeLeftReplay cap)) inventoryL inventoryR beforeL beforeR inL inR outL outR runL runR
          (cutAmbient prior) (cutRows prior actor) of
        (ambient, rows, frameL, frameR) =>
          (\empty => l3r65MemberPositive member (trans
            (nativePairedSelectionLength cap actor {row} pair inventoryL inventoryR beforeL beforeR) (cong length empty)),
           l3r64UpdateMappedCut nameEq (currentNameBijection (endpointRenaming inputs)) actor prior ambient rows frameL frameR)
%unbound_implicits off

||| Choose the literal left residual head's owner. Group that owner and
||| its mapped peer on the two defined residual runs, then keep the two
||| exact complements, updated cut, ledger, and original endpoint bridges.
0 nativeGroupHead :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {initial, endL, endR : SystemState name key value world error} ->
  {tapeL : Transitions initial endL} -> {tapeR : Transitions initial endR} ->
  (inputs : SameOrchestrationModuloGenerated nameEq keyEq tapeL tapeR) ->
  {protocol : RegistrationProtocol key value world error} -> NativeEpisodeInputs protocol inputs ->
  {originalL, tailL : List (L3R61Forward tapeL)} -> {originalR, remainingR : List (L3R61Forward tapeR)} ->
  (head : L3R61Forward tapeL) ->
  L3R62Inventory nameEq keyEq tapeL tapeL originalL -> L3R62Inventory nameEq keyEq tapeR tapeR originalR ->
  L3R65Cursor nameEq keyEq (currentNameBijection (endpointRenaming inputs)) originalL originalR (head :: tailL) remainingR ->
  (afterL : List (L3R61Forward tapeL) ** afterR : List (L3R61Forward tapeR) **
   selectedL : List (L3R61Forward tapeL) ** selectedR : List (L3R61Forward tapeR) **
    (L3R61Partition (forwardActor head) (head :: tailL) selectedL afterL,
     L3R61Partition (renameForward (currentNameBijection (endpointRenaming inputs)) (forwardActor head)) remainingR selectedR afterR,
     Elem head selectedL, Not (selectedR = []),
     L3R65Cursor nameEq keyEq (currentNameBijection (endpointRenaming inputs)) originalL originalR afterL afterR))
nativeGroupHead {nameEq} {keyEq} inputs cap head inventoryL inventoryR cursor =
  case l3r63ReadQuietLetter nameEq keyEq head (replayQuiet (nativeLeftReplay cap)) (residualMemberL (cursorLedger cursor) Here) inventoryL of
    readback => case l3r61GroupActor nameEq keyEq (replayIndependent (nativeLeftReplay cap)) (forwardActor head) (cursorRunL cursor) of
      (selectedL ** afterL ** cutL ** imageL ** (partL, blockL, remainingL, bridgeL)) =>
        case l3r61GroupActor nameEq keyEq (replayIndependent (nativeRightReplay cap))
            (renameForward (currentNameBijection (endpointRenaming inputs)) (forwardActor head)) (cursorRunR cursor) of
          (selectedR ** afterR ** cutR ** imageR ** (partR, blockR, suffixRunR, bridgeR)) =>
            case nativeComparePeel inputs cap (forwardActor head)
                (MkL3R65ActiveRow (quietComponent readback) (quietParent readback) (quietBit readback)
                  (quietTable readback) (quietUndo readback) (quietView readback) (quietLookup readback))
                (l3r63PartitionOwnMember partL Here Refl) inventoryL inventoryR (cursorLedger cursor) partL partR
                (cursorCutL cursor) (cursorCutR cursor) cutL cutR blockL blockR (cursorCut cursor) of
              (nonemptyR, cut) => (afterL ** afterR ** selectedL ** selectedR **
                (partL, partR, l3r63PartitionOwnMember partL Here Refl, nonemptyR,
                  MkL3R65Cursor cutL cutR imageL imageR remainingL suffixRunR
                    (transitive (EffectStateEquivalence keyEq) bridgeL (cursorBridgeL cursor))
                    (transitive (EffectStateEquivalence keyEq) bridgeR (cursorBridgeR cursor)) cut
                    (l3r65PeelLedger nameEq (currentNameBijection (endpointRenaming inputs)) (forwardActor head)
                      (cursorLedger cursor) partL partR)))
%unbound_implicits off

||| Exhaustion is simultaneous. A right residual head traces to an
||| actual right Active original, hence to an actual left Active peer
||| by support reflection. Its nonempty original selection cannot
||| have the same literal-program length as the empty left selection.
0 nativeEmptyLeft :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {initial, endL, endR : SystemState name key value world error} ->
  {tapeL : Transitions initial endL} -> {tapeR : Transitions initial endR} ->
  (inputs : SameOrchestrationModuloGenerated nameEq keyEq tapeL tapeR) -> {protocol : RegistrationProtocol key value world error} -> NativeEpisodeInputs protocol inputs ->
  {originalL : List (L3R61Forward tapeL)} -> {originalR, residualR : List (L3R61Forward tapeR)} ->
  L3R62Inventory nameEq keyEq tapeL tapeL originalL -> L3R62Inventory nameEq keyEq tapeR tapeR originalR ->
  L3R65Ledger (currentNameBijection (endpointRenaming inputs)) originalL originalR [] residualR -> residualR = []
nativeEmptyLeft _ _ {residualR = []} _ _ _ = Refl
nativeEmptyLeft {name} {nameEq} {keyEq} {endL} {tapeL} {tapeR} inputs cap {originalL} {originalR}
    {residualR = head :: rest} inventoryL inventoryR ledger =
  case l3r62PartitionWord nameEq (renameForward (currentNameBijection (endpointRenaming inputs)) actor) (head :: rest) of
    (selected ** others ** part) => void (reject part
      (l3r63PartitionOwnMember part Here (sym (renameRightInverse (currentNameBijection (endpointRenaming inputs)) (forwardActor head))))
      (l3r63ReadQuietLetter nameEq keyEq head (replayQuiet (nativeRightReplay cap)) (residualMemberR ledger Here) inventoryR))
  where
    0 actor : name
    actor = renameBackward (currentNameBijection (endpointRenaming inputs)) (forwardActor head)

    0 reject : {selected, others : List (L3R61Forward tapeR)} ->
      L3R61Partition (renameForward (currentNameBijection (endpointRenaming inputs)) actor) (head :: rest) selected others ->
      Elem head selected -> L3R63QuietLetterAt nameEq keyEq tapeR originalR head -> Void
    reject {selected} part member readback = case l3r65RecoverSelections actor ledger L3R61PartitionNil part
          (Right (\empty => l3r65MemberPositive member (cong length empty))) of
      (_ ** _ ** (beforeL, beforeR)) => count beforeL beforeR
        (nativeActiveFromRight inputs (nativePaired cap) (nativeLeftUnique cap) (nativeRightUnique cap)
          (nativeLeftReplay cap) (nativeRightReplay cap) (forwardActor head) (MkL3R65ActiveRow (quietComponent readback)
          (quietParent readback) (quietBit readback) (quietTable readback) (quietUndo readback) (quietView readback) (quietLookup readback)))
      where
        0 count : {priorL : List (L3R61Forward tapeL)} -> {priorR : List (L3R61Forward tapeR)} ->
          L3R61Partition actor originalL [] priorL ->
          L3R61Partition (renameForward (currentNameBijection (endpointRenaming inputs)) actor) originalR selected priorR ->
          L3R65ActiveRow nameEq endL actor -> Void
        count beforeL beforeR row = l3r65MemberPositive member
          (sym (nativePairedSelectionLength cap actor {row} (nativeActiveEpisodePair inputs (nativePaired cap) (nativeLeftUnique cap)
            (nativeRightUnique cap) (nativeLeftReplay cap) (nativeRightReplay cap) actor row) inventoryL inventoryR beforeL beforeR))
%unbound_implicits off

||| Iterate genuine bilateral peels by a structural bound on the left
||| residual length. Zero left letters force simultaneous exhaustion.
0 nativeFoldCommon :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {initial, endL, endR : SystemState name key value world error} ->
  {tapeL : Transitions initial endL} -> {tapeR : Transitions initial endR} ->
  (fuel : Nat) -> (inputs : SameOrchestrationModuloGenerated nameEq keyEq tapeL tapeR) -> {protocol : RegistrationProtocol key value world error} -> NativeEpisodeInputs protocol inputs ->
  {originalL, remainingL : List (L3R61Forward tapeL)} -> {originalR, remainingR : List (L3R61Forward tapeR)} ->
  L3R62Inventory nameEq keyEq tapeL tapeL originalL -> L3R62Inventory nameEq keyEq tapeR tapeR originalR ->
  L3R65Cursor nameEq keyEq (currentNameBijection (endpointRenaming inputs)) originalL originalR remainingL remainingR ->
  LTE (length remainingL) fuel ->
  L3R64MappedProjectedCut (currentNameBijection (endpointRenaming inputs))
    (projectEffectState @{nameEq} endL) (projectEffectState @{nameEq} endR)
nativeFoldCommon {nameEq} {keyEq} _ inputs cap {originalL} {remainingL = []} {originalR} inventoryL inventoryR cursor _ =
  l3r65FinishCursor (currentNameBijection (endpointRenaming inputs))
    (replace {p = L3R65Cursor nameEq keyEq (currentNameBijection (endpointRenaming inputs)) originalL originalR []}
      (nativeEmptyLeft inputs cap inventoryL inventoryR (cursorLedger cursor)) cursor)
nativeFoldCommon Z _ _ {remainingL = _ :: _} _ _ _ LTEZero impossible
nativeFoldCommon (S fuel) inputs cap {remainingL = head :: _} inventoryL inventoryR cursor (LTESucc bound) =
  case nativeGroupHead inputs cap head inventoryL inventoryR cursor of
    (_ ** _ ** _ ** _ ** (partL, _, _, _, next)) =>
      nativeFoldCommon fuel inputs cap inventoryL inventoryR next (transitive (l3r65HeadPeelBound partL) bound)
%unbound_implicits off

||| Produce both defined projected runs from the actual aligned physical
||| originals, start the ledger at the real common empty registry, and
||| obtain all-name ordered rows and exact ambient at the original ends.
export
0 nativeOriginalProjectedCut :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {initial, endL, endR : SystemState name key value world error} ->
  {tapeL : Transitions initial endL} -> {tapeR : Transitions initial endR} ->
  (inputs : SameOrchestrationModuloGenerated nameEq keyEq tapeL tapeR) -> {protocol : RegistrationProtocol key value world error} -> NativeEpisodeInputs protocol inputs ->
  L3R64MappedProjectedCut (currentNameBijection (endpointRenaming inputs))
    (projectEffectState @{nameEq} endL) (projectEffectState @{nameEq} endR)
nativeOriginalProjectedCut {nameEq} {keyEq} {initial} {tapeL} {tapeR} inputs cap =
  case l3r63OriginalRetainedRun nameEq keyEq tapeL (replayInitialEmpty (nativeLeftReplay cap)) (replayAligned (nativeLeftReplay cap)) (replayIndependent (nativeLeftReplay cap)) of
    (wordL ** imageL ** (inventoryL, runsL, bridgeL)) =>
      case l3r63OriginalRetainedRun nameEq keyEq tapeR (replayInitialEmpty (nativeRightReplay cap)) (replayAligned (nativeRightReplay cap)) (replayIndependent (nativeRightReplay cap)) of
        (wordR ** imageR ** (inventoryR, runsR, bridgeR)) =>
          nativeFoldCommon (length wordL) inputs cap inventoryL inventoryR
            (MkL3R65Cursor (projectEffectState @{nameEq} initial) (projectEffectState @{nameEq} initial)
              imageL imageR runsL runsR bridgeL bridgeR
              (l3r64OriginMappedCut nameEq (currentNameBijection (endpointRenaming inputs)) initial (replayInitialEmpty (nativeLeftReplay cap)))
              (l3r65InitialLedger (currentNameBijection (endpointRenaming inputs)))) reflexive

||| Exact native effect observations do not depend on schedules. Lemma 72
||| supplies the two pointwise same-name effect frames; the native fold uses
||| the aligned executions and the unchanged TraceIndependent of the originals.
export
0 nativeFrameProjectedCut :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {protocol : RegistrationProtocol key value world error} ->
  {initial, endL, endR : SystemState name key value world error} ->
  {tapeL : Transitions initial endL} -> {tapeR : Transitions initial endR} ->
  (inputs : SameOrchestrationModuloGenerated nameEq keyEq tapeL tapeR) ->
  NativeEpisodeInputs protocol inputs ->
  (left : NativeEndpointFrame {protocol} {nameEq} {keyEq} tapeL) ->
  (right : NativeEndpointFrame {protocol} {nameEq} {keyEq} tapeR) ->
  L3R64MappedProjectedCut (currentNameBijection (endpointRenaming inputs))
    (projectEffectState @{nameEq} (frameFinal left)) (projectEffectState @{nameEq} (frameFinal right))
nativeFrameProjectedCut inputs cap left right =
  compare (nativeOriginalProjectedCut inputs cap)
    (endpointEffectsEquivalent (frameEndpoint left)) (endpointEffectsEquivalent (frameEndpoint right))
  where
    0 compare : {beforeL, beforeR, afterL, afterR : EffectState name key value world} ->
      L3R64MappedProjectedCut (currentNameBijection (endpointRenaming inputs)) beforeL beforeR ->
      EffectStateRelated keyEq beforeL afterL -> EffectStateRelated keyEq beforeR afterR ->
      L3R64MappedProjectedCut (currentNameBijection (endpointRenaming inputs)) afterL afterR
    compare (MkL3R64MappedProjectedCut ambient rows) (MkEffectStateRelated ambientL rowsL)
        (MkEffectStateRelated ambientR rowsR) =
      MkL3R64MappedProjectedCut (trans (sym ambientL) (trans ambient ambientR))
        (\actor => trans (sym (rowsL actor)) (trans (rows actor)
          (rowsR (renameForward (currentNameBijection (endpointRenaming inputs)) actor))))

||| Exact native effect observation at the two guard-preserving canonical
||| endpoints. Their physical block orders and availability cuts may differ.
||| Lemma 72's projected endpoint equations transport the original effect
||| comparison across the two actual canonicalizations.
export
0 nativeCanonicalProjectedCut :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {protocol : RegistrationProtocol key value world error} ->
  {initial, endL, endR : SystemState name key value world error} ->
  {tapeL : Transitions initial endL} -> {tapeR : Transitions initial endR} ->
  (inputs : SameOrchestrationModuloGenerated nameEq keyEq tapeL tapeR) ->
  GeneratedOrchestrationMatched name key world error value nameEq tapeL tapeR
    (generatedGenerationBijection inputs) ->
  UniqueRawNameInsertions name key world error value nameEq keyEq tapeL ->
  UniqueRawNameInsertions name key world error value nameEq keyEq tapeR ->
  (left : IndependentCanonicalSchedule name key world error value protocol nameEq keyEq tapeL) ->
  (right : IndependentCanonicalSchedule name key world error value protocol nameEq keyEq tapeR) ->
  L3R64MappedProjectedCut (currentNameBijection (endpointRenaming inputs))
    (projectEffectState @{nameEq} (canonicalFinal (canonicalSchedule left)))
    (projectEffectState @{nameEq} (canonicalFinal (canonicalSchedule right)))
nativeCanonicalProjectedCut inputs matched uniqueL uniqueR left right =
  nativeFrameProjectedCut inputs
    (MkNativeEpisodeInputs (chainReplayCapital (capitalPremises left))
      (chainReplayCapital (capitalPremises right)) uniqueL uniqueR (generatedOrchestrationForgetOrder matched))
    (nativeSortedFrame left uniqueL) (nativeSortedFrame right uniqueR)

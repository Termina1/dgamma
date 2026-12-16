module DGamma.CP5L3R65GroupHead

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.Core
import DGamma.CP5L3R61Forward
import DGamma.CP5L3R61GroupActor
import DGamma.CP5L3R61Partition
import DGamma.CP5L3R62Inventory
import DGamma.CP5L3R63PartitionOwnMember
import DGamma.CP5L3R63QuietLetterAt
import DGamma.CP5L3R63ReadQuietLetter
import DGamma.CP5L3R65ActiveRow
import DGamma.CP5L3R65Capital
import DGamma.CP5L3R65ComparePeel
import DGamma.CP5L3R65Cursor
import DGamma.CP5L3R65Ledger
import DGamma.CP5L3R65PeelLedger
import DGamma.Metatheory
import Data.List.Elem
import Decidable.Equality

%default total
%unbound_implicits off

||| Choose the literal left residual head's owner. Group that owner and
||| its mapped peer on the two defined residual runs, then keep the two
||| exact complements, updated cut, ledger, and original endpoint bridges.
public export
0 l3r65GroupHead :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {initial, endL, endR : SystemState name key value world error} ->
  {tapeL : Transitions initial endL} -> {tapeR : Transitions initial endR} ->
  (inputs : SameOrchestrationModuloGenerated nameEq keyEq tapeL tapeR) -> L3R65Capital inputs ->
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
l3r65GroupHead {nameEq} {keyEq} inputs cap head inventoryL inventoryR cursor =
  case l3r63ReadQuietLetter nameEq keyEq head (originalQuietL cap) (residualMemberL (cursorLedger cursor) Here) inventoryL of
    readback => case l3r61GroupActor nameEq keyEq (originalIndependentL cap) (forwardActor head) (cursorRunL cursor) of
      (selectedL ** afterL ** cutL ** imageL ** (partL, blockL, remainingL, bridgeL)) =>
        case l3r61GroupActor nameEq keyEq (originalIndependentR cap)
            (renameForward (currentNameBijection (endpointRenaming inputs)) (forwardActor head)) (cursorRunR cursor) of
          (selectedR ** afterR ** cutR ** imageR ** (partR, blockR, suffixRunR, bridgeR)) =>
            case l3r65ComparePeel inputs cap (forwardActor head)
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

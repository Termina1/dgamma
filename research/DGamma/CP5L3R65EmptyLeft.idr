module DGamma.CP5L3R65EmptyLeft

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R61Forward
import DGamma.CP5L3R61Partition
import DGamma.CP5L3R62Inventory
import DGamma.CP5L3R62PartitionWord
import DGamma.CP5L3R63PartitionOwnMember
import DGamma.CP5L3R63QuietLetterAt
import DGamma.CP5L3R63ReadQuietLetter
import DGamma.CP5L3R65ActiveFromRight
import DGamma.CP5L3R65ActiveRow
import DGamma.CP5L3R65Capital
import DGamma.CP5L3R65Ledger
import DGamma.CP5L3R65MemberPositive
import DGamma.CP5L3R65PairedSelectionLength
import DGamma.CP5L3R65ReadPair
import DGamma.CP5L3R65RecoverSelections
import Data.List
import Data.List.Elem
import Decidable.Equality

%default total
%unbound_implicits off

||| Exhaustion is simultaneous. A right residual head traces to an
||| actual right Active original, hence to an actual left Active peer
||| by the inverse map and R46. Its nonempty original selection cannot
||| have the same literal-program length as the empty left selection.
public export
0 l3r65EmptyLeft :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {initial, endL, endR : SystemState name key value world error} ->
  {tapeL : Transitions initial endL} -> {tapeR : Transitions initial endR} ->
  (inputs : SameOrchestrationModuloGenerated nameEq keyEq tapeL tapeR) -> L3R65Capital inputs ->
  {originalL : List (L3R61Forward tapeL)} -> {originalR, residualR : List (L3R61Forward tapeR)} ->
  L3R62Inventory nameEq keyEq tapeL tapeL originalL -> L3R62Inventory nameEq keyEq tapeR tapeR originalR ->
  L3R65Ledger (currentNameBijection (endpointRenaming inputs)) originalL originalR [] residualR -> residualR = []
l3r65EmptyLeft _ _ {residualR = []} _ _ _ = Refl
l3r65EmptyLeft {name} {nameEq} {keyEq} {endL} {tapeL} {tapeR} inputs cap {originalL} {originalR}
    {residualR = head :: rest} inventoryL inventoryR ledger =
  case l3r62PartitionWord nameEq (renameForward (currentNameBijection (endpointRenaming inputs)) actor) (head :: rest) of
    (selected ** others ** part) => void (reject part
      (l3r63PartitionOwnMember part Here (sym (renameRightInverse (currentNameBijection (endpointRenaming inputs)) (forwardActor head))))
      (l3r63ReadQuietLetter nameEq keyEq head (originalQuietR cap) (residualMemberR ledger Here) inventoryR))
  where
    0 actor : name
    actor = renameBackward (currentNameBijection (endpointRenaming inputs)) (forwardActor head)

    0 reject : {selected, others : List (L3R61Forward tapeR)} ->
      L3R61Partition (renameForward (currentNameBijection (endpointRenaming inputs)) actor) (head :: rest) selected others ->
      Elem head selected -> L3R63QuietLetterAt nameEq keyEq tapeR originalR head -> Void
    reject {selected} part member readback = case l3r65RecoverSelections actor ledger L3R61PartitionNil part
          (Right (\empty => l3r65MemberPositive member (cong length empty))) of
      (_ ** _ ** (beforeL, beforeR)) => count beforeL beforeR
        (l3r65ActiveFromRight inputs cap (forwardActor head) (MkL3R65ActiveRow (quietComponent readback)
          (quietParent readback) (quietBit readback) (quietTable readback) (quietUndo readback) (quietView readback) (quietLookup readback)))
      where
        0 count : {priorL : List (L3R61Forward tapeL)} -> {priorR : List (L3R61Forward tapeR)} ->
          L3R61Partition actor originalL [] priorL ->
          L3R61Partition (renameForward (currentNameBijection (endpointRenaming inputs)) actor) originalR selected priorR ->
          L3R65ActiveRow nameEq endL actor -> Void
        count beforeL beforeR row = l3r65MemberPositive member
          (sym (l3r65PairedSelectionLength cap actor {row} (l3r65ReadPair inputs cap actor row) inventoryL inventoryR beforeL beforeR))

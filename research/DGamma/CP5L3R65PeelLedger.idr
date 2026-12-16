module DGamma.CP5L3R65PeelLedger

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5L3R61Forward
import DGamma.CP5L3R61Partition
import DGamma.CP5L3R61PartitionUnique
import DGamma.CP5L3R62EraseOwn
import DGamma.CP5L3R65ComplementMember
import DGamma.CP5L3R65Ledger
import DGamma.CP5L3R65LiftForeignSelection
import Data.List.Elem
import Decidable.Equality

%default total
%unbound_implicits off

||| The picked actor has two empty selections after the peel. For every
||| other left name, distinctness holds on the right by the inverse law,
||| and the two selections are unchanged in their own coordinates.
public export
0 l3r65PeelLedger :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {initial, endL, endR : SystemState name key value world error} ->
  {tapeL : Transitions initial endL} -> {tapeR : Transitions initial endR} ->
  (nameEq : DecEq name) -> (raw : NameBijection name) -> (picked : name) ->
  {originalL, beforeL, removedL, afterL : List (L3R61Forward tapeL)} ->
  {originalR, beforeR, removedR, afterR : List (L3R61Forward tapeR)} ->
  L3R65Ledger raw originalL originalR beforeL beforeR ->
  L3R61Partition picked beforeL removedL afterL ->
  L3R61Partition (renameForward raw picked) beforeR removedR afterR ->
  L3R65Ledger raw originalL originalR afterL afterR
l3r65PeelLedger {name} {tapeL} {tapeR} nameEq raw picked {originalL} {originalR} {afterL} {afterR} ledger peelL peelR =
  MkL3R65Ledger (\member => residualMemberL ledger (l3r65ComplementMember peelL member))
    (\member => residualMemberR ledger (l3r65ComplementMember peelR member)) transport
  where
    0 transport : (watcher : name) ->
      {selectedL, othersL : List (L3R61Forward tapeL)} -> {selectedR, othersR : List (L3R61Forward tapeR)} ->
      L3R61Partition watcher afterL selectedL othersL ->
      L3R61Partition (renameForward raw watcher) afterR selectedR othersR ->
      Either (selectedL = [], selectedR = [])
        (keepL : List (L3R61Forward tapeL) ** keepR : List (L3R61Forward tapeR) **
          (L3R61Partition watcher originalL selectedL keepL,
           L3R61Partition (renameForward raw watcher) originalR selectedR keepR))
    transport watcher remainsL remainsR = case decEq @{nameEq} picked watcher of
      Yes Refl => case l3r61PartitionUnique remainsL (l3r62EraseOwn peelL) of
        (goneL, _) => case l3r61PartitionUnique remainsR (l3r62EraseOwn peelR) of
          (goneR, _) => Left (goneL, goneR)
      No apart => case l3r65LiftForeignSelection nameEq watcher apart peelL remainsL of
        (_ ** priorL) => case l3r65LiftForeignSelection nameEq (renameForward raw watcher)
          (\same => apart (trans (sym (renameLeftInverse raw picked))
            (trans (cong (renameBackward raw) same) (renameLeftInverse raw watcher)))) peelR remainsR of
          (_ ** priorR) => residualSelections ledger watcher priorL priorR

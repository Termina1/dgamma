module DGamma.CP5L3R65ComparePeel

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R61Forward
import DGamma.CP5L3R61Partition
import DGamma.CP5L3R61Run
import DGamma.CP5L3R62Inventory
import DGamma.CP5L3R64CompareActiveSelections
import DGamma.CP5L3R64MappedProjectedCut
import DGamma.CP5L3R64UpdateMappedCut
import DGamma.CP5L3R65ActiveRow
import DGamma.CP5L3R65Capital
import DGamma.CP5L3R65Ledger
import DGamma.CP5L3R65MemberPositive
import DGamma.CP5L3R65PairedSelectionLength
import DGamma.CP5L3R65ReadPair
import DGamma.CP5L3R65RecoverSelections
import DGamma.Metatheory
import Data.List
import Data.List.Elem
import Decidable.Equality

%default total
%unbound_implicits off

||| Lift the selected residual blocks to their exact original subwords.
||| The mapped selection is also nonempty by literal program length;
||| R64 then compares the two defined grouped applications at this cut.
public export
0 l3r65ComparePeel :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {initial, endL, endR : SystemState name key value world error} ->
  {tapeL : Transitions initial endL} -> {tapeR : Transitions initial endR} ->
  (inputs : SameOrchestrationModuloGenerated nameEq keyEq tapeL tapeR) -> L3R65Capital inputs ->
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
l3r65ComparePeel {nameEq} inputs cap actor row member inventoryL inventoryR ledger partL partR inL inR outL outR runL runR prior =
  case l3r65RecoverSelections actor ledger partL partR (Left (\empty => l3r65MemberPositive member (cong length empty))) of
    (_ ** _ ** (beforeL, beforeR)) => case l3r65ReadPair inputs cap actor row of
      pair => case l3r64CompareActiveSelections actor pair (originalEmpty cap) (originalAlignedL cap) (originalAlignedR cap)
          (originalIndependentL cap) inventoryL inventoryR beforeL beforeR inL inR outL outR runL runR
          (cutAmbient prior) (cutRows prior actor) of
        (ambient, rows, frameL, frameR) =>
          (\empty => l3r65MemberPositive member (trans
            (l3r65PairedSelectionLength cap actor {row} pair inventoryL inventoryR beforeL beforeR) (cong length empty)),
           l3r64UpdateMappedCut nameEq (currentNameBijection (endpointRenaming inputs)) actor prior ambient rows frameL frameR)

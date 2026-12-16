module DGamma.CP5L3R65FoldCommon

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R61Forward
import DGamma.CP5L3R62Inventory
import DGamma.CP5L3R64MappedProjectedCut
import DGamma.CP5L3R65Capital
import DGamma.CP5L3R65Cursor
import DGamma.CP5L3R65EmptyLeft
import DGamma.CP5L3R65FinishCursor
import DGamma.CP5L3R65GroupHead
import DGamma.CP5L3R65HeadPeelBound
import DGamma.Metatheory
import Data.List
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

||| Iterate genuine bilateral peels by a structural bound on the left
||| residual length. Zero left letters force simultaneous exhaustion.
public export
0 l3r65FoldCommon :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {initial, endL, endR : SystemState name key value world error} ->
  {tapeL : Transitions initial endL} -> {tapeR : Transitions initial endR} ->
  (fuel : Nat) -> (inputs : SameOrchestrationModuloGenerated nameEq keyEq tapeL tapeR) -> L3R65Capital inputs ->
  {originalL, remainingL : List (L3R61Forward tapeL)} -> {originalR, remainingR : List (L3R61Forward tapeR)} ->
  L3R62Inventory nameEq keyEq tapeL tapeL originalL -> L3R62Inventory nameEq keyEq tapeR tapeR originalR ->
  L3R65Cursor nameEq keyEq (currentNameBijection (endpointRenaming inputs)) originalL originalR remainingL remainingR ->
  LTE (length remainingL) fuel ->
  L3R64MappedProjectedCut (currentNameBijection (endpointRenaming inputs))
    (projectEffectState @{nameEq} endL) (projectEffectState @{nameEq} endR)
l3r65FoldCommon {nameEq} {keyEq} _ inputs cap {originalL} {remainingL = []} {originalR} inventoryL inventoryR cursor _ =
  l3r65FinishCursor (currentNameBijection (endpointRenaming inputs))
    (replace {p = L3R65Cursor nameEq keyEq (currentNameBijection (endpointRenaming inputs)) originalL originalR []}
      (l3r65EmptyLeft inputs cap inventoryL inventoryR (cursorLedger cursor)) cursor)
l3r65FoldCommon Z _ _ {remainingL = _ :: _} _ _ _ LTEZero impossible
l3r65FoldCommon (S fuel) inputs cap {remainingL = head :: _} inventoryL inventoryR cursor (LTESucc bound) =
  case l3r65GroupHead inputs cap head inventoryL inventoryR cursor of
    (_ ** _ ** _ ** _ ** (partL, _, _, _, next)) =>
      l3r65FoldCommon fuel inputs cap inventoryL inventoryR next (transitive (l3r65HeadPeelBound partL) bound)

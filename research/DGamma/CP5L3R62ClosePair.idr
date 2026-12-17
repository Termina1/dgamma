module DGamma.CP5L3R62ClosePair

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5L3R58AdvanceSplit
import DGamma.CP5L3R61Forward
import DGamma.CP5L3R61Partition
import DGamma.CP5L3R61PartitionUnique
import DGamma.CP5L3R62CloseInventory
import DGamma.CP5L3R62EraseForeign
import DGamma.CP5L3R62Inventory
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| Compose two actual consecutive Unloads of distinct actors. The second
||| Unload erases exactly the word already selected for it before the first
||| Unload, including its occurrences and stamps. No swap is asserted.
public export
0 l3r62ClosePair :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (left, right : name) -> (0 distinct : Not (left = right)) ->
  {first, before, middle, afterState, last : SystemState name key value world error} -> {whole : Transitions first last} ->
  (physical : Transitions first before) -> {letters : List (L3R61Forward whole)} ->
  (0 firstClose : checkedApplyAction @{nameEq} @{keyEq} (LUnload left) before = Just (LUnloadTag, middle)) ->
  (0 secondClose : checkedApplyAction @{nameEq} @{keyEq} (LUnload right) middle = Just (LUnloadTag, afterState)) ->
  (0 suffix : Transitions afterState last) ->
  (0 split : appendTransitions physical (MoreTransitions (Fired nameEq keyEq (LUnload left) LUnloadTag firstClose)
    (MoreTransitions (Fired nameEq keyEq (LUnload right) LUnloadTag secondClose) suffix)) = whole) ->
  L3R62Inventory nameEq keyEq whole physical letters ->
  (leftWord : List (L3R61Forward whole) ** rightWord : List (L3R61Forward whole) **
   midWord : List (L3R61Forward whole) ** finalWord : List (L3R61Forward whole) **
   rightOthers : List (L3R61Forward whole) **
    (L3R61Partition left letters leftWord midWord,
     L3R61Partition right letters rightWord rightOthers,
     L3R61Partition right midWord rightWord finalWord,
     L3R62Inventory nameEq keyEq whole (appendTransitions physical (MoreTransitions (Fired nameEq keyEq (LUnload left) LUnloadTag firstClose)
       (MoreTransitions (Fired nameEq keyEq (LUnload right) LUnloadTag secondClose) NoTransitions))) finalWord))
l3r62ClosePair nameEq keyEq left right distinct {before} {middle} {afterState} {last} {whole} physical firstClose secondClose suffix split original =
  case actorInventory original right of
    (rightWord ** rightOthers ** (rightPartition, _)) =>
      case l3r62CloseInventory nameEq keyEq left physical firstClose (MoreTransitions rightEdge suffix) split original of
        (leftWord ** midWord ** (leftPartition, afterFirst)) =>
          case l3r62CloseInventory nameEq keyEq right (appendTransitions physical (MoreTransitions leftEdge NoTransitions)) secondClose suffix
              (l3r58AdvanceSplit physical leftEdge (MoreTransitions rightEdge suffix) split) afterFirst of
            (erased ** finalWord ** (secondPartition, afterSecond)) =>
              case l3r62EraseForeign distinct leftPartition rightPartition of
                (_ ** rightAfterLeft) => case l3r61PartitionUnique rightAfterLeft secondPartition of
                  (Refl, _) => (leftWord ** rightWord ** midWord ** finalWord ** rightOthers **
                    (leftPartition, rightPartition, secondPartition,
                      replace {p = \consumed => L3R62Inventory nameEq keyEq whole consumed finalWord}
                        (appendTransitionsAssociative physical (MoreTransitions leftEdge NoTransitions) (MoreTransitions rightEdge NoTransitions)) afterSecond))
  where
    0 leftEdge : Transition before middle
    leftEdge = Fired nameEq keyEq (LUnload left) LUnloadTag firstClose

    0 rightEdge : Transition middle afterState
    rightEdge = Fired nameEq keyEq (LUnload right) LUnloadTag secondClose

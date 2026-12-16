module DGamma.CP5L3R63ReadQuietLetter

import DGamma.Calculus
import DGamma.CP5L3R61Forward
import DGamma.CP5L3R62Inventory
import DGamma.CP5L3R63CapturedMember
import DGamma.CP5L3R63PartitionOwnMember
import DGamma.CP5L3R63QuietLetterAt
import DGamma.CP5L3R63QuietSelected
import Data.List.Elem
import Decidable.Equality

%default total
%unbound_implicits off

||| Read one survivor from a literal endpoint inventory, using exactly its
||| own actor's selection rather than a newly computed actor word.
public export
0 l3r63ReadQuietLetter :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  {first, last : SystemState name key value world error} -> {whole : Transitions first last} ->
  {word : List (L3R61Forward whole)} -> (letter : L3R61Forward whole) ->
  (0 settled : quiet @{nameEq} @{keyEq} last = True) -> Elem letter word ->
  L3R62Inventory nameEq keyEq whole whole word -> L3R63QuietLetterAt nameEq keyEq whole word letter
l3r63ReadQuietLetter nameEq keyEq letter settled inWord current =
  case actorInventory current (forwardActor letter) of
    (selected ** complement ** (partitioned, observed)) =>
      case l3r63PartitionOwnMember partitioned inWord Refl of
        inSelection => case l3r63QuietSelected nameEq keyEq (forwardActor letter) settled inSelection observed of
          (component ** parent ** bit ** table ** view ** undo ** stamp ** (found, target, count, block)) =>
            case l3r63CapturedMember block inSelection of
              (nameDict, keyDict, sameComponent, sameOpening) =>
                MkL3R63QuietLetterAt selected complement partitioned inSelection component parent bit table view undo stamp
                  found target count block nameDict keyDict sameComponent sameOpening

module DGamma.L2R109TransportUnique

import Data.DPair
import Data.List
import Data.Maybe
import Decidable.Equality
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP4RuntimeBindings
import DGamma.CP5UniqueRawNameInsertions
import DGamma.L2R72PhysicalCut
import DGamma.L2R75NativeRequests
import DGamma.L2R104OriginSlot
import DGamma.L2R108OldRequestWord
import DGamma.L2R108ReachedCore
import DGamma.L2R109ReplayedSuffix
import DGamma.L2R109WholeRelocation
import DGamma.L2R104DestinationSlot
import DGamma.L2R104DestinationOfOrigin
import DGamma.L2R109OriginBirth

%default total
%unbound_implicits off

||| Pull two actual reached occurrences back to original occurrences of
||| that raw name. Apply original uniqueness and then invert the slot map.
export
0 transportUnique : {name, key, world, error : Type} -> {value : key -> Type} ->
  {0 a, z : SystemState name key value world error} -> {0 tape : Transitions a z} ->
  {owner, child, root : name} -> {moving : Component key value world error} ->
  (birth : LocatedActionOccurrence (OInsert root Root moving) tape) -> {0 k : Nat} ->
  (cut : PhysicalCut (beforeActionOccurrence birth) k) ->
  {0 prior : DGamma.CP3.AvailabilityTrace name key world error value (beforeActionOccurrence birth)} ->
  (run : WholeRelocation owner child root moving birth cut prior) ->
  {0 ne : DecEq name} -> {0 ke : DecEq key} ->
  (0 unique : UniqueRawNameInsertions name key world error value ne ke tape) ->
  UniqueRawNameInsertions name key world error value ne ke (wholeTape run)
transportUnique {name} {key} {world} {error} {value} {tape} birth {k} cut run unique = MkUniqueRawNameInsertions samePosition
  where
    0 samePosition : (n : name) -> (p, q : Parent name) -> (c, d : Component key value world error) ->
      (left : LocatedActionOccurrence (OInsert n p c) (wholeTape run)) ->
      (right : LocatedActionOccurrence (OInsert n q d) (wholeTape run)) ->
      locatedActionOrdinal left = locatedActionOrdinal right
    samePosition n p q c d left right =
      case originBirth birth cut run n p c left of
        (lp ** lc ** l ** atLeft) => case originBirth birth cut run n q d right of
          (rp ** rc ** r ** atRight) => trans (sym (destinationOfOrigin k (locatedActionOrdinal left)))
            (trans (cong (destinationSlot k) (trans (sym atLeft)
              (trans (uniqueInsertionPosition unique n lp rp lc rc l r) atRight)))
              (destinationOfOrigin k (locatedActionOrdinal right)))

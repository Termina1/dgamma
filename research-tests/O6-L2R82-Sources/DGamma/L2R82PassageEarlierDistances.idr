module DGamma.L2R82PassageEarlierDistances

import Data.List
import Data.List.Elem
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP5AvailabilityAwarePlacement
import DGamma.L2R5RootCatalog
import DGamma.L2R6Anchors
import DGamma.L2R74QuietExtension
import DGamma.L2R81QuietPrefixDistance

%default total
%unbound_implicits off

||| Prefix members keep their full distance coordinate on both quiet
||| extensions of the actual same indexed tape. Their rank order follows
||| from the common catalog prefix, not any global equality of tapes.
export
0 passageEarlierDistances : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} ->
  {first, pivot, oldEnd, newEnd : SystemState name key value world error} ->
  {past : Transitions first pivot} -> {old : Transitions first oldEnd} -> {new : Transitions first newEnd} ->
  (oldQuiet : QuietExtension ne ke past old) -> (newQuiet : QuietExtension ne ke past new) ->
  (base : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value past) ->
  (left : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value old) ->
  (right : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value new) ->
  (entry : RootCatalogEntry name key world error value) -> (0 member : Elem entry (scanRootCatalog 0 base)) ->
  rootDistance ne ke left (catalogOrdinal entry) = rootDistance ne ke right (catalogOrdinal entry)
passageEarlierDistances oldQuiet newQuiet base left right entry member = trans
  (quietPrefixDistance oldQuiet base left entry member) (sym (quietPrefixDistance newQuiet base right entry member))

module DGamma.L2R82AnchoredPassageRank

import Data.List
import Data.Maybe
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5AvailabilityAwarePlacement
import DGamma.L2R5RootCatalog
import DGamma.L2R6Anchors
import DGamma.L2R18NativePassage
import DGamma.L2R74QuietExtension
import DGamma.L2R77RankedNativeLex
import DGamma.L2R82AnchoredPassageDistance
import DGamma.L2R82PassageRankFromStrict

%default total
%unbound_implicits off

||| Genuine quiet non-birth crossing with an actual early Just anchor.
||| No anchor is invented for the unanchored branch and no operational or
||| phase guard follows from the numerical rank certificate.
export
0 anchoredPassageRank : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} ->
  {first, oldEnd, newEnd : SystemState name key value world error} ->
  {old : Transitions first oldEnd} -> {new : Transitions first newEnd} ->
  (passage : NativeRootPassage name key world error value old new) ->
  (oldQuiet : QuietExtension ne ke (passagePrefix passage) old) -> (newQuiet : QuietExtension ne ke (passagePrefix passage) new) ->
  (base : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value (passagePrefix passage)) ->
  (left : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value old) ->
  (right : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value new) ->
  (0 skip : (root : name) -> (comp : Component key value world error) -> Not (passageCrossed passage = OInsert root Root comp)) ->
  (anchor : Nat) -> (0 anchored : anchorOf ne ke right (transitionCount (passagePrefix passage)) = Just anchor) ->
  RankedNativeLex ne ke left right (passageRoot passage) (length (scanRootCatalog 0 base))
anchoredPassageRank passage oldQuiet newQuiet base left right skip anchor anchored =
  passageRankFromStrict passage oldQuiet newQuiet base left right skip
    (fst (anchoredPassageDistance passage oldQuiet newQuiet base left right skip anchor anchored))

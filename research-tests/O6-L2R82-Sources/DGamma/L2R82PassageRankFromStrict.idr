module DGamma.L2R82PassageRankFromStrict

import Data.List
import Data.Nat
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5AvailabilityAwarePlacement
import DGamma.L2R5RootCatalog
import DGamma.L2R6Anchors
import DGamma.L2R18NativePassage
import DGamma.L2R74QuietExtension
import DGamma.L2R77RankedNativeLex
import DGamma.L2R82PassageOldCatalog
import DGamma.L2R82PassageNewCatalog
import DGamma.L2R82PassageEarlierDistances
import DGamma.L2R82RankFromCatalogSplice

%default total
%unbound_implicits off

||| Supply all non-selected rank laws from genuine native geometry. The
||| remaining inequality is on the two physical births, not a rank premise.
export
0 passageRankFromStrict : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} ->
  {first, oldEnd, newEnd : SystemState name key value world error} ->
  {old : Transitions first oldEnd} -> {new : Transitions first newEnd} ->
  (passage : NativeRootPassage name key world error value old new) ->
  (oldQuiet : QuietExtension ne ke (passagePrefix passage) old) -> (newQuiet : QuietExtension ne ke (passagePrefix passage) new) ->
  (base : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value (passagePrefix passage)) ->
  (left : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value old) ->
  (right : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value new) ->
  (0 skip : (root : name) -> (comp : Component key value world error) -> Not (passageCrossed passage = OInsert root Root comp)) ->
  (0 strict : LT (rootDistance ne ke right (transitionCount (passagePrefix passage)))
      (rootDistance ne ke left (S (transitionCount (passagePrefix passage))))) ->
  RankedNativeLex ne ke left right (passageRoot passage) (length (scanRootCatalog 0 base))
passageRankFromStrict {ne} {ke} passage oldQuiet newQuiet base left right skip strict =
  rankFromCatalogSplice ne ke left right (scanRootCatalog 0 base)
    (scanRootCatalog (S (S (transitionCount (passagePrefix passage)))) (passageOldTailTrail passage))
    (passageRoot passage) (passageComponent passage) (S (transitionCount (passagePrefix passage))) (transitionCount (passagePrefix passage))
    (passageOldCatalog ne ke passage base left skip) (passageNewCatalog ne ke passage base right skip)
    (passageEarlierDistances oldQuiet newQuiet base left right) strict

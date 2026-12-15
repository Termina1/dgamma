module DGamma.L2R81YieldEarlierDistances

import Data.Fin
import Data.List.Elem
import Data.Maybe
import Decidable.Equality
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5AvailabilityAwarePlacement
import DGamma.L2R5RootCatalog
import DGamma.L2R6Anchors
import DGamma.L2R10OrdinalData
import DGamma.L2R11OpaqueCore
import DGamma.L2R12PacketContiguity
import DGamma.L2R72RestoredPassage
import DGamma.L2R72RestoredPacketTape
import DGamma.L2R72RestoredPacketTrail
import DGamma.L2R74QuietExtension
import DGamma.L2R74NewQuietExtension
import DGamma.L2R75NativeSegmentCut
import DGamma.L2R75MixedPacketCut
import DGamma.L2R75NativeRequests
import DGamma.L2R75CheckedReplay
import DGamma.L2R75MixedPacketRead
import DGamma.L2R75MixedPacketTape
import DGamma.L2R75MixedPacketTrail
import DGamma.L2R79RetainedBeginFinish
import DGamma.L2R81MixedYieldQuietExtension
import DGamma.L2R81QuietPrefixDistance

%default total
%unbound_implicits off

||| Earlier physical catalog rows have equal distance coordinates on the
||| two literal endpoints, not just equally many rows or equal actions.
export
0 yieldEarlierDistances :
  {first, oldEnd, newEnd : SystemState Nat Bool (\_ => Unit) Unit String} ->
  {run : Transitions first oldEnd} -> {root : Nat} -> {comp : Component Bool (\_ => Unit) Unit String} ->
  {actual : RestoredPassage run root comp newEnd} -> (one : MixedPacketRead actual FZ) ->
  (recorded : RetainedBeginFinish (mixedCoreRest one)) ->
  (row : RootCatalogEntry Nat Bool Unit String (\_ => Unit)) ->
  (0 member : Elem row (scanRootCatalog 0 (passagePrefixTrail (reachedPassage actual)))) ->
  rootDistance (fst fixtureDictionaries) (snd fixtureDictionaries) (mixedPacketTrail one) (catalogOrdinal row) =
  rootDistance (fst fixtureDictionaries) (snd fixtureDictionaries)
    (restoredPacketTrail (oldFamily actual) (newFamily actual) (reachedPassage actual)) (catalogOrdinal row)
yieldEarlierDistances {actual} one recorded row member = trans
  (quietPrefixDistance (mixedYieldQuietExtension one recorded) (passagePrefixTrail (reachedPassage actual)) (mixedPacketTrail one) row member)
  (sym (quietPrefixDistance (newQuietExtension actual) (passagePrefixTrail (reachedPassage actual))
    (restoredPacketTrail (oldFamily actual) (newFamily actual) (reachedPassage actual)) row member))

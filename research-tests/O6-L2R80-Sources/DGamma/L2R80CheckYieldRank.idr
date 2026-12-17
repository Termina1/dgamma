module DGamma.L2R80CheckYieldRank

import Data.Fin
import Data.List
import Data.Maybe
import Decidable.Equality
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5AvailabilityAwarePlacement
import DGamma.L2R2SmallStates
import DGamma.L2R8NativeWords
import DGamma.L2R5RootCatalog
import DGamma.L2R10OrdinalData
import DGamma.L2R11OpaqueCore
import DGamma.L2R12PacketContiguity
import DGamma.L2R72RestoredPassage
import DGamma.L2R72RestoredPacketTape
import DGamma.L2R72RestoredPacketTrail
import DGamma.L2R75NativeSegmentCut
import DGamma.L2R75MixedPacketCut
import DGamma.L2R75NativeRequests
import DGamma.L2R75CheckedReplay
import DGamma.L2R75MixedPacketRead
import DGamma.L2R75MixedPacketTape
import DGamma.L2R75MixedPacketTrail
import DGamma.L2R77RankedNativeLex
import DGamma.L2R77RankLexRefusal
import DGamma.L2R77ReadRankedCatalogLex

%default total
%unbound_implicits off

||| Check both actual distance vectors at the physical pre-core catalog
||| rank. The destination is R72's tape; there is no k=0 replay trial.
export
checkYieldRank : {first, oldEnd, newEnd : SystemState Nat Bool (\_ => Unit) Unit String} ->
  {run : Transitions first oldEnd} -> {root : Nat} -> {comp : Component Bool (\_ => Unit) Unit String} ->
  {actual : RestoredPassage run root comp newEnd} -> (one : MixedPacketRead actual FZ) ->
  Either RankLexRefusal (RankedNativeLex (fst fixtureDictionaries) (snd fixtureDictionaries) (mixedPacketTrail one)
    (restoredPacketTrail (oldFamily actual) (newFamily actual) (reachedPassage actual)) root
    (length (scanRootCatalog 0 (passagePrefixTrail (reachedPassage actual)))))
checkYieldRank {root} {actual} one = readRankedCatalogLex (fst fixtureDictionaries) (snd fixtureDictionaries)
  (mixedPacketTrail one) (restoredPacketTrail (oldFamily actual) (newFamily actual) (reachedPassage actual)) root
  (length (scanRootCatalog 0 (passagePrefixTrail (reachedPassage actual))))

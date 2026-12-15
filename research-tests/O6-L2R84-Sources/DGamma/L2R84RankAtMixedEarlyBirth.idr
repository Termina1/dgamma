module DGamma.L2R84RankAtMixedEarlyBirth

import Data.Fin
import Data.List
import Data.Maybe
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5AvailabilityAwarePlacement
import DGamma.L2R72RestoredPacketTape
import DGamma.L2R72RestoredPacketTrail
import DGamma.L2R5RootCatalog
import DGamma.L2R6Anchors
import DGamma.L2R10OrdinalData
import DGamma.L2R11OpaqueCore
import DGamma.L2R12PacketContiguity
import DGamma.L2R18NativePassage
import DGamma.L2R72RestoredPassage
import DGamma.L2R74QuietExtension
import DGamma.L2R75NativeSegmentCut
import DGamma.L2R75MixedPacketCut
import DGamma.L2R75NativeRequests
import DGamma.L2R75CheckedReplay
import DGamma.L2R75MixedPacketRead
import DGamma.L2R75MixedPacketTape
import DGamma.L2R75MixedPacketTrail
import DGamma.L2R75AnchoredPacketMacro
import DGamma.L2R77RankedNativeLex
import DGamma.L2R81MixedCoordinatesFromRestoration
import DGamma.L2R84PassageRankFromShortQuiet

%default total
%unbound_implicits off

||| Rank a literal crossing ending on a mixed read, using the admitted
||| restored anchor at the actual early birth and a native count equation.
||| Name and rank belong to this passage and to its supplied indexed prefix trace.
export
0 rankAtMixedEarlyBirth :
  {first, originalEnd, restoredEnd, lateEnd : SystemState Nat Bool (\_ => Unit) Unit String} ->
  {run : Transitions first originalEnd} -> {root : Nat} -> {comp : Component Bool (\_ => Unit) Unit String} ->
  {actual : RestoredPassage run root comp restoredEnd} -> {slot : Fin 4} ->
  (0 admitted : AnchoredPacketMacro actual) -> (early : MixedPacketRead actual slot) ->
  {late : Transitions first lateEnd} -> (passage : NativeRootPassage Nat Bool Unit String (\_ => Unit) late (mixedPacketTape early)) ->
  (lead : Transitions (oldFamily actual 0) (passageSource passage)) ->
  (0 prefixExact : appendTransitions (passagePrefix (reachedPassage actual)) lead = NativeRootPassage.passagePrefix passage) ->
  (0 countExact : transitionCount (NativeRootPassage.passagePrefix passage) = transitionCount (passagePrefix (reachedPassage actual)) + S (finToNat slot)) ->
  (lateQuiet : QuietExtension (fst fixtureDictionaries) (snd fixtureDictionaries) (passagePrefix (reachedPassage actual)) late) ->
  (earlyQuiet : QuietExtension (fst fixtureDictionaries) (snd fixtureDictionaries) (passagePrefix (reachedPassage actual)) (mixedPacketTape early)) ->
  (base : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace Nat Bool Unit String (\_ => Unit) (NativeRootPassage.passagePrefix passage)) ->
  (left : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace Nat Bool Unit String (\_ => Unit) late) ->
  (0 skip : (actor : Nat) -> (component : Component Bool (\_ => Unit) Unit String) -> Not (passageCrossed passage = OInsert actor Root component)) ->
  RankedNativeLex (fst fixtureDictionaries) (snd fixtureDictionaries) left (mixedPacketTrail early)
    (NativeRootPassage.passageRoot passage) (length (scanRootCatalog 0 base))
rankAtMixedEarlyBirth {actual} admitted early passage lead prefixExact countExact lateQuiet earlyQuiet base left skip =
  passageRankFromShortQuiet passage (passagePrefix (reachedPassage actual)) lead prefixExact lateQuiet earlyQuiet
    base left (mixedPacketTrail early) skip (macroAnchor admitted)
    (trans (cong (anchorOf (fst fixtureDictionaries) (snd fixtureDictionaries) (mixedPacketTrail early)) countExact)
      (trans (fst (mixedCoordinatesFromRestoration early earlyQuiet)) (macroAnchorExact admitted)))

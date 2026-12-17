module DGamma.L2R76FirstPrimitiveRemoveLeg

import Data.DPair
import Data.Fin
import Data.List
import Data.Maybe
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.L2R10OrdinalData
import DGamma.L2R11OpaqueCore
import DGamma.L2R12PacketContiguity
import DGamma.L2R72RestoredPassage
import DGamma.L2R75NativeSegmentCut
import DGamma.L2R75MixedPacketCut
import DGamma.L2R75CheckedReplay
import DGamma.L2R75NativeRequests
import DGamma.L2R75MixedPacketRead
import DGamma.L2R75MixedPacketTape
import DGamma.L2R76RemovePairPrefix
import Data.Vect
import DGamma.Coeffects
import DGamma.CP5AvailabilityAwarePlacement
import DGamma.L2R5Extensional
import DGamma.L2R5RootCatalog
import DGamma.L2R6Anchors
import DGamma.L2R18NativePassage
import DGamma.L2R18PhaseLexMove
import DGamma.L2R74NativeCatalogLex
import DGamma.L2R75MixedPacketTrail
import DGamma.L2R75OriginalMacroTrail
import DGamma.L2R75PrimitivePacketLeg
import DGamma.L2R76FirstRemoveEndpoints
import DGamma.L2R76FirstRemoveExternal
import DGamma.L2R76FirstRemoveGeometry

%default total
%unbound_implicits off

||| Complete the first R75 leg on these literal tapes given the exact
||| per-leg Lex witness. Geometry, order and native endpoint are produced,
||| not taken as additional premises. Scanner checks are separate.
export
0 firstPrimitiveRemoveLeg : {first, oldEnd, newEnd : SystemState Nat Bool (\_ => Unit) Unit String} ->
  {run : Transitions first oldEnd} -> {root : Nat} -> {comp : Component Bool (\_ => Unit) Unit String} ->
  {actual : RestoredPassage run root comp newEnd} ->
  (middle : MixedPacketRead actual (FS (FS (FS FZ)))) ->
  (0 lex : NativeCatalogLex (fst fixtureDictionaries) (snd fixtureDictionaries)
    (originalMacroTrail actual) (mixedPacketTrail middle) root) ->
  PrimitivePacketLeg (originalMacroTrail actual) (mixedPacketTrail middle) root comp (ORemove 5)
    (transitionCount (passagePrefix (reachedPassage actual)) + 4)
firstPrimitiveRemoveLeg {actual} middle lex = case firstRemoveGeometry {actual} middle of
  (geometry ** (sameRoot, sameComponent, sameAction, sameCut)) => MkPrimitivePacketLeg geometry sameRoot sameComponent sameAction sameCut
    (firstRemoveExternal middle) (fst (firstRemoveEndpoints middle)) lex

module DGamma.L2R75MixedPacketRead

import Data.Fin
import Data.Maybe
import Decidable.Equality
import DGamma.Calculus
import DGamma.L2R10OrdinalData
import DGamma.L2R11OpaqueCore
import DGamma.L2R12PacketContiguity
import DGamma.L2R72RestoredPassage
import DGamma.L2R75NativeSegmentCut
import DGamma.L2R75MixedPacketCut
import DGamma.Coeffects
import DGamma.L2R75NativeRequests
import DGamma.L2R75CheckedReplay

%default total
%unbound_implicits off

||| Successful operational readback at an interior cut. The unchanged
||| leading packet piece is native; the trailing piece is re-executed from
||| the checked Root result. The exact restored suffix's action/tag requests
||| are independently re-executed from that new core end. No phase scan,
||| endpoint equality, or primitive square is inferred by success here.
public export
record MixedPacketRead
  {first, oldEnd, newEnd : SystemState Nat Bool (\_ => Unit) Unit String}
  {run : Transitions first oldEnd} {root : Nat} {comp : Component Bool (\_ => Unit) Unit String}
  (actual : RestoredPassage run root comp newEnd) (slot : Fin 4) where
  constructor MkMixedPacketRead
  mixedCut : MixedPacketCut actual slot
  mixedInserted : SystemState Nat Bool (\_ => Unit) Unit String
  0 mixedAbsent : lookupFiber @{fst fixtureDictionaries}
    {name = Nat} {key = Bool} {world = Unit} {error = String} {value = \_ => Unit}
    (passageRoot (reachedPassage actual)) (registry (segmentState mixedCut)) = Nothing
  0 mixedRootCheck : checkedApplyAction @{fst fixtureDictionaries} @{snd fixtureDictionaries}
    (OInsert (passageRoot (reachedPassage actual)) Root (passageComponent (reachedPassage actual)))
    (segmentState mixedCut) = Just (OInsertTag, mixedInserted)
  mixedCoreRest : CheckedReplay mixedInserted (nativeRequests (segmentRight mixedCut))
  mixedSuffix : CheckedReplay (replayedEnd mixedCoreRest) (nativeRequests (passageNewSuffix (reachedPassage actual)))

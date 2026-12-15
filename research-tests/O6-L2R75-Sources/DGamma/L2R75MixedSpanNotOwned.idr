module DGamma.L2R75MixedSpanNotOwned

import Data.Fin
import Data.Maybe
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.L2R2SmallStates
import DGamma.L2R10OrdinalData
import DGamma.L2R11OpaqueCore
import DGamma.L2R12PacketContiguity
import DGamma.L2R72RestoredPassage
import DGamma.L2R75NativeSegmentCut
import DGamma.L2R75MixedPacketCut
import DGamma.L2R75NativeRequests
import DGamma.L2R75CheckedReplay
import DGamma.L2R75MixedPacketRead
import DGamma.L2R75MixedPacketTape
import DGamma.CP5ActorLifecycleOnlyExtended
import DGamma.L2R72OwnedCoreNoExternal
import DGamma.L2R75MixedRootOccurrence
import DGamma.L2R75NoRootAcrossSpan

%default total
%unbound_implicits off

||| The actual interior Root is an external separator: the original core
||| fragment, this Root, and the newly replayed core fragment cannot be one
||| ActorLifecycleOnlyExtended interval. This does not deny phase scanner
||| success on that tape, nor any different interval or primitive crossing.
export
0 mixedSpanNotOwned :
  {first, oldEnd, newEnd : SystemState Nat Bool (\_ => Unit) Unit String} ->
  {run : Transitions first oldEnd} -> {root : Nat} -> {comp : Component Bool (\_ => Unit) Unit String} ->
  {actual : RestoredPassage run root comp newEnd} -> {slot : Fin 4} ->
  (middle : MixedPacketRead actual slot) -> {actor : Nat} ->
  (0 owned : ActorLifecycleOnlyExtended (fst fixtureDictionaries) actor
    (appendTransitions (segmentLeft (mixedCut middle)) (MoreTransitions (locatedTransition (mixedRootOccurrence middle))
      (replayedTape (mixedCoreRest middle))))) -> Void
mixedSpanNotOwned middle owned = noRootAcrossSpan (segmentLeft (mixedCut middle)) (locatedTransition (mixedRootOccurrence middle))
  (replayedTape (mixedCoreRest middle)) (RootInsertStep (locatedAction (mixedRootOccurrence middle)))
  (ownedCoreNoExternal (fst fixtureDictionaries) owned)

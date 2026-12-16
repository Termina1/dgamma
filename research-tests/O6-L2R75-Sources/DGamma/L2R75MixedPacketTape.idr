module DGamma.L2R75MixedPacketTape

import Data.Fin
import Data.Maybe
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.L2R2SmallStates
import DGamma.L2R11OpaqueCore
import DGamma.L2R75MixedPacketCut
import DGamma.L2R75NativeRequests
import DGamma.L2R10OrdinalData
import DGamma.L2R12PacketContiguity
import DGamma.L2R72RestoredPassage
import DGamma.L2R75NativeSegmentCut
import DGamma.L2R75CheckedReplay
import DGamma.L2R75MixedPacketRead

%default total
%unbound_implicits off

||| Literal unchanged prefix and old packet fragment; a real Root step;
||| then the two newly checked continuations. The resulting endpoint is
||| the state actually reached by the mixed-order suffix replay.
public export
mixedPacketTape :
  {first, oldEnd, newEnd : SystemState Nat Bool (\_ => Unit) Unit String} ->
  {run : Transitions first oldEnd} -> {root : Nat} -> {comp : Component Bool (\_ => Unit) Unit String} ->
  {actual : RestoredPassage run root comp newEnd} -> {slot : Fin 4} ->
  (middle : MixedPacketRead actual slot) -> Transitions first (replayedEnd (mixedSuffix middle))
mixedPacketTape {actual} middle = appendTransitions
  (appendTransitions (passagePrefix (reachedPassage actual)) (segmentLeft (mixedCut middle)))
  (MoreTransitions (Fired (fst fixtureDictionaries) (snd fixtureDictionaries)
    (OInsert (passageRoot (reachedPassage actual)) Root (passageComponent (reachedPassage actual))) OInsertTag (mixedRootCheck middle))
    (appendTransitions (replayedTape (mixedCoreRest middle)) (replayedTape (mixedSuffix middle))))

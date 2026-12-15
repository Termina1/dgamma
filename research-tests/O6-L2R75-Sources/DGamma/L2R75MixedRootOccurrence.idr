module DGamma.L2R75MixedRootOccurrence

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

%default total
%unbound_implicits off

||| A physical occurrence with its entire native before and after runs.
||| The inserted action is the same Root as in both end tapes.
public export
mixedRootOccurrence :
  {first, oldEnd, newEnd : SystemState Nat Bool (\_ => Unit) Unit String} ->
  {run : Transitions first oldEnd} -> {root : Nat} -> {comp : Component Bool (\_ => Unit) Unit String} ->
  {actual : RestoredPassage run root comp newEnd} -> {slot : Fin 4} ->
  (middle : MixedPacketRead actual slot) ->
  LocatedActionOccurrence (OInsert (passageRoot (reachedPassage actual)) Root (passageComponent (reachedPassage actual))) (mixedPacketTape middle)
mixedRootOccurrence {actual} middle = MkLocatedActionOccurrence
  (segmentState (mixedCut middle)) (mixedInserted middle)
  (appendTransitions (passagePrefix (reachedPassage actual)) (segmentLeft (mixedCut middle)))
  (Fired (fst fixtureDictionaries) (snd fixtureDictionaries)
    (OInsert (passageRoot (reachedPassage actual)) Root (passageComponent (reachedPassage actual))) OInsertTag (mixedRootCheck middle))
  (appendTransitions (replayedTape (mixedCoreRest middle)) (replayedTape (mixedSuffix middle))) Refl Refl

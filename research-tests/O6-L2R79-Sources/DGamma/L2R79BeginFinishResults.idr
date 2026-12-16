module DGamma.L2R79BeginFinishResults

import Data.DPair
import Data.Fin
import Data.Maybe
import Decidable.Equality
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP4RuntimeBindings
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
import DGamma.L2R78RetainedFinish
import DGamma.L2R79RetainedBeginFinish
import DGamma.L2R79BeginLocalSquare

%default total
%unbound_implicits off

||| Compare the two real subsequent Finish results after the Begin swap.
||| Both equations already use the same fixture dictionaries; coherence
||| compares snapshots without identifying any key decision closures.
export
0 beginFinishResults :
  {first, oldEnd, newEnd : SystemState Nat Bool (\_ => Unit) Unit String} ->
  {run : Transitions first oldEnd} -> {root : Nat} -> {comp : Component Bool (\_ => Unit) Unit String} ->
  {actual : RestoredPassage run root comp newEnd} ->
  (two : MixedPacketRead actual (FS FZ)) -> (one : MixedPacketRead actual FZ) ->
  (left : RetainedFinish (mixedCoreRest two)) -> (right : RetainedBeginFinish (mixedCoreRest one)) ->
  runtimeSnapshot (retainedAfter left) = runtimeSnapshot (retainedFinished right)
beginFinishResults two one left right = cong snd (justInjective
  (trans (sym (cong observeActionResult (checkedActionProjects (fst fixtureDictionaries) (snd fixtureDictionaries)
    (LAdvance 2) (mixedInserted two) (retainedAfter left) LFinishTag (retainedFinishCheck left))))
    (trans (applyActionObservationCoherent (fst fixtureDictionaries) (snd fixtureDictionaries)
      (LAdvance 2) (mixedInserted two) (retainedOpened right) (beginLocalSquare two one right))
      (cong observeActionResult (checkedActionProjects (fst fixtureDictionaries) (snd fixtureDictionaries)
        (LAdvance 2) (retainedOpened right) (retainedFinished right) LFinishTag (retainedNextCheck right))))))

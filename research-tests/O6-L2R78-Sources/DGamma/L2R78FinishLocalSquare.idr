module DGamma.L2R78FinishLocalSquare

import Data.DPair
import Data.Fin
import Data.List
import Data.Maybe
import Data.Nat
import Decidable.Equality
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP3
import DGamma.CP4RuntimeBindings
import DGamma.L2R2SmallStates
import DGamma.L2R10OrdinalData
import DGamma.L2R11OpaqueCore
import DGamma.L2R12PacketContiguity
import DGamma.L2R13PacketEndpointTransport
import DGamma.L2R75NativeSegmentCut
import DGamma.L2R75MixedPacketCut
import DGamma.L2R75NativeRequests
import DGamma.L2R75CheckedReplay
import DGamma.L2R75MixedPacketRead
import DGamma.L2R72RestoredPassage
import DGamma.L2R78FinishNeighbors
import DGamma.L2R78RetainedFinish
import DGamma.L2R14ActionShapes
import DGamma.L2R14LocalOperations
import DGamma.L2R76RootInsertSnapshot
import DGamma.L2R78PairCheckedFinish
import DGamma.L2R78OldFinishCheck
import DGamma.L2R78WidthFirstFinishCheck
import DGamma.L2R78FinishRootDistinct
import DGamma.L2R78TwoCutOpenedRow

%default total
%unbound_implicits off

||| Pair the native Finishes at one observed opened row and use both
||| actual Root insertions. The shared payload carries the old callback's
||| real result and undo; ordered replacement commutes with the fresh head.
export
0 finishLocalSquare :
  {first, oldEnd, newEnd : SystemState Nat Bool (\_ => Unit) Unit String} ->
  {run : Transitions first oldEnd} -> {root : Nat} -> {comp : Component Bool (\_ => Unit) Unit String} ->
  {actual : RestoredPassage run root comp newEnd} ->
  {three : MixedPacketRead actual (FS (FS FZ))} -> {two : MixedPacketRead actual (FS FZ)} ->
  (neighbors : FinishNeighbors three two) -> RetainedFinish (mixedCoreRest two) ->
  runtimeSnapshot (mixedInserted three) = runtimeSnapshot (rightFinished neighbors)
finishLocalSquare {actual} {three} {two} neighbors retained = case twoCutOpenedRow actual (mixedCut two) of
  (row ** found) => case pairCheckedFinish (fst fixtureDictionaries) (snd fixtureDictionaries)
    2 (passageRoot (reachedPassage actual)) (\same => finishRootDistinct two (sym same)) (passageComponent (reachedPassage actual))
    (segmentState (mixedCut two)) (mixedInserted two) row found (mixedRootCheck two)
    (segmentState (mixedCut three)) (rightFinished neighbors) oldChecked newChecked of
    (afterWorld ** payload ** (leftShape, rightShape)) =>
      trans late (trans (cong add (nativeActionShapeSnapshot (segmentState (mixedCut three)) oldChecked leftShape))
        (trans (sym (commute afterWorld payload)) (sym (trans
          (nativeActionShapeSnapshot (rightFinished neighbors) newChecked rightShape)
          (cong (writeOwner afterWorld payload) early)))))
  where
    0 oldChecked : checkedApplyAction @{fst fixtureDictionaries} @{snd fixtureDictionaries}
      (LAdvance 2) (segmentState (mixedCut two)) = Just (LFinishTag, segmentState (mixedCut three))
    oldChecked = oldFinishCheck actual (mixedCut two) (mixedCut three)

    0 newChecked : checkedApplyAction @{fst fixtureDictionaries} @{snd fixtureDictionaries}
      (LAdvance 2) (mixedInserted two) = Just (LFinishTag, rightFinished neighbors)
    newChecked = widthFirstFinishCheck neighbors retained

    0 add : RuntimeSnapshot Nat Bool Unit String (\_ => Unit) -> RuntimeSnapshot Nat Bool Unit String (\_ => Unit)
    add (MkRuntimeSnapshot ambient entries) = MkRuntimeSnapshot ambient
      (Bind (passageRoot (reachedPassage actual)) (freshFiber (passageComponent (reachedPassage actual)) Root) :: entries)

    0 writeOwner : Unit -> Fiber Nat Bool (\_ => Unit) Unit String ->
      RuntimeSnapshot Nat Bool Unit String (\_ => Unit) -> RuntimeSnapshot Nat Bool Unit String (\_ => Unit)
    writeOwner ambient payload (MkRuntimeSnapshot _ entries) = MkRuntimeSnapshot ambient
      (replaceEntries @{fst fixtureDictionaries} 2 payload entries)

    0 late : runtimeSnapshot (mixedInserted three) = add (runtimeSnapshot (segmentState (mixedCut three)))
    late = rootInsertSnapshot (fst fixtureDictionaries) (snd fixtureDictionaries) (passageRoot (reachedPassage actual))
      (passageComponent (reachedPassage actual)) (segmentState (mixedCut three)) (mixedInserted three) OInsertTag (mixedRootCheck three)

    0 early : runtimeSnapshot (mixedInserted two) = add (runtimeSnapshot (segmentState (mixedCut two)))
    early = rootInsertSnapshot (fst fixtureDictionaries) (snd fixtureDictionaries) (passageRoot (reachedPassage actual))
      (passageComponent (reachedPassage actual)) (segmentState (mixedCut two)) (mixedInserted two) OInsertTag (mixedRootCheck two)

    0 commute : (ambient : Unit) -> (payload : Fiber Nat Bool (\_ => Unit) Unit String) ->
      writeOwner ambient payload (add (runtimeSnapshot (segmentState (mixedCut two)))) =
      add (writeOwner ambient payload (runtimeSnapshot (segmentState (mixedCut two))))
    commute ambient payload = cong (MkRuntimeSnapshot ambient)
      (localReplaceFreshHead (fst fixtureDictionaries) 2 (passageRoot (reachedPassage actual)) payload
        (freshFiber (passageComponent (reachedPassage actual)) Root) (bindings (registry (segmentState (mixedCut two))))
        (\same => finishRootDistinct two (sym same)) (decEq @{fst fixtureDictionaries} 2 (passageRoot (reachedPassage actual))) Refl)

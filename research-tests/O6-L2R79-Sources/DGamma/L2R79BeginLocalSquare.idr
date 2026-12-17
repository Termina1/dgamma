module DGamma.L2R79BeginLocalSquare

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
import DGamma.L2R79RetainedBeginFinish
import DGamma.L2R14ActionShapes
import DGamma.L2R14LocalOperations
import DGamma.L2R76RootInsertSnapshot
import DGamma.L2R79PairCheckedBegin
import DGamma.L2R79OldBeginCheck
import DGamma.L2R79BeginRootDistinct
import DGamma.L2R79OneCutOwner

%default total
%unbound_implicits off

||| Pair the native Begins at one observed inactive owner and use both
||| actual Root insertions. The shared payload retains the captured target view; ordered replacement commutes with the fresh head.
export
0 beginLocalSquare :
  {first, oldEnd, newEnd : SystemState Nat Bool (\_ => Unit) Unit String} ->
  {run : Transitions first oldEnd} -> {root : Nat} -> {comp : Component Bool (\_ => Unit) Unit String} ->
  {actual : RestoredPassage run root comp newEnd} ->
  (two : MixedPacketRead actual (FS FZ)) -> (one : MixedPacketRead actual FZ) ->
  (retained : RetainedBeginFinish (mixedCoreRest one)) ->
  runtimeSnapshot (mixedInserted two) = runtimeSnapshot (retainedOpened retained)
beginLocalSquare {actual} two one retained = case oneCutOwner actual (mixedCut one) of
  (row ** found) => case pairCheckedBegin (fst fixtureDictionaries) (snd fixtureDictionaries)
    2 (passageRoot (reachedPassage actual)) (\same => beginRootDistinct one (sym same)) (passageComponent (reachedPassage actual))
    (segmentState (mixedCut one)) (mixedInserted one) row found (mixedRootCheck one)
    (segmentState (mixedCut two)) (retainedOpened retained) oldChecked newChecked of
    (afterWorld ** payload ** (leftShape, rightShape)) =>
      trans late (trans (cong add (nativeActionShapeSnapshot (segmentState (mixedCut two)) oldChecked leftShape))
        (trans (sym (commute afterWorld payload)) (sym (trans
          (nativeActionShapeSnapshot (retainedOpened retained) newChecked rightShape)
          (cong (writeOwner afterWorld payload) early)))))
  where
    0 oldChecked : checkedApplyAction @{fst fixtureDictionaries} @{snd fixtureDictionaries}
      (LBegin 2) (segmentState (mixedCut one)) = Just (LBeginTag, segmentState (mixedCut two))
    oldChecked = oldBeginCheck actual (mixedCut one) (mixedCut two)

    0 newChecked : checkedApplyAction @{fst fixtureDictionaries} @{snd fixtureDictionaries}
      (LBegin 2) (mixedInserted one) = Just (LBeginTag, retainedOpened retained)
    newChecked = retainedBeginCheck retained

    0 add : RuntimeSnapshot Nat Bool Unit String (\_ => Unit) -> RuntimeSnapshot Nat Bool Unit String (\_ => Unit)
    add (MkRuntimeSnapshot ambient entries) = MkRuntimeSnapshot ambient
      (Bind (passageRoot (reachedPassage actual)) (freshFiber (passageComponent (reachedPassage actual)) Root) :: entries)

    0 writeOwner : Unit -> Fiber Nat Bool (\_ => Unit) Unit String ->
      RuntimeSnapshot Nat Bool Unit String (\_ => Unit) -> RuntimeSnapshot Nat Bool Unit String (\_ => Unit)
    writeOwner ambient payload (MkRuntimeSnapshot _ entries) = MkRuntimeSnapshot ambient
      (replaceEntries @{fst fixtureDictionaries} 2 payload entries)

    0 late : runtimeSnapshot (mixedInserted two) = add (runtimeSnapshot (segmentState (mixedCut two)))
    late = rootInsertSnapshot (fst fixtureDictionaries) (snd fixtureDictionaries) (passageRoot (reachedPassage actual))
      (passageComponent (reachedPassage actual)) (segmentState (mixedCut two)) (mixedInserted two) OInsertTag (mixedRootCheck two)

    0 early : runtimeSnapshot (mixedInserted one) = add (runtimeSnapshot (segmentState (mixedCut one)))
    early = rootInsertSnapshot (fst fixtureDictionaries) (snd fixtureDictionaries) (passageRoot (reachedPassage actual))
      (passageComponent (reachedPassage actual)) (segmentState (mixedCut one)) (mixedInserted one) OInsertTag (mixedRootCheck one)

    0 commute : (ambient : Unit) -> (payload : Fiber Nat Bool (\_ => Unit) Unit String) ->
      writeOwner ambient payload (add (runtimeSnapshot (segmentState (mixedCut one)))) =
      add (writeOwner ambient payload (runtimeSnapshot (segmentState (mixedCut one))))
    commute ambient payload = cong (MkRuntimeSnapshot ambient)
      (localReplaceFreshHead (fst fixtureDictionaries) 2 (passageRoot (reachedPassage actual)) payload
        (freshFiber (passageComponent (reachedPassage actual)) Root) (bindings (registry (segmentState (mixedCut one))))
        (\same => beginRootDistinct one (sym same)) (decEq @{fst fixtureDictionaries} 2 (passageRoot (reachedPassage actual))) Refl)

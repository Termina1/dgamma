module DGamma.L2R80PairYieldBegins

import Data.DPair
import Data.Fin
import Data.List
import Data.Maybe
import Decidable.Equality
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP5AvailabilityAwarePlacement
import DGamma.CP4RuntimeBindings
import DGamma.L2R2SmallStates
import DGamma.L2R10OrdinalData
import DGamma.L2R11OpaqueCore
import DGamma.L2R12PacketContiguity
import DGamma.L2R14ActionShapes
import DGamma.L2R71InactiveInsertFrame
import DGamma.L2R71PairedBeginShape
import DGamma.L2R72RestoredPassage
import DGamma.L2R75NativeSegmentCut
import DGamma.L2R75MixedPacketCut
import DGamma.L2R75NativeRequests
import DGamma.L2R75CheckedReplay
import DGamma.L2R75MixedPacketRead
import DGamma.L2R79OneCutOwner
import DGamma.L2R79RetainedBeginFinish
import DGamma.L2R80OldYieldCheck

%default total
%unbound_implicits off

||| Frame the same owner and target lookup through BOTH actual insert
||| orders, then invert the two actual fixture-dictionary Begin equations.
export
0 pairYieldBegins :
  {first, oldEnd, newEnd : SystemState Nat Bool (\_ => Unit) Unit String} ->
  {run : Transitions first oldEnd} -> {root : Nat} -> {comp : Component Bool (\_ => Unit) Unit String} ->
  {actual : RestoredPassage run root comp newEnd} -> (one : MixedPacketRead actual FZ) ->
  (recorded : RetainedBeginFinish (mixedCoreRest one)) ->
  (owner : Fiber Nat Bool (\_ => Unit) Unit String ** begun : Fiber Nat Bool (\_ => Unit) Unit String **
    (lookupFiber @{fst fixtureDictionaries} 2 (registry (mixedInserted one)) = Just owner,
     lookupFiber @{fst fixtureDictionaries} 2 (registry (newFamily actual 1)) = Just owner,
     NativeActionShape Nat Bool Unit String (\_ => Unit) (fst fixtureDictionaries) (snd fixtureDictionaries)
       (LBegin 2) (mixedInserted one) LBeginTag
       (MkRuntimeSnapshot (worldState (mixedInserted one)) (replaceEntries @{fst fixtureDictionaries} 2 begun (bindings (registry (mixedInserted one))))),
     NativeActionShape Nat Bool Unit String (\_ => Unit) (fst fixtureDictionaries) (snd fixtureDictionaries)
       (LBegin 2) (newFamily actual 1) LBeginTag
       (MkRuntimeSnapshot (worldState (newFamily actual 1)) (replaceEntries @{fst fixtureDictionaries} 2 begun (bindings (registry (newFamily actual 1)))))))
pairYieldBegins {actual} one recorded = case oneCutOwner actual (mixedCut one) of
  (owner ** found) => case inactiveInsertFrame (fst fixtureDictionaries) (snd fixtureDictionaries) 2 5 childForeign
    (ChildOf 2) (smallComponent False) (oldFamily actual 0) (segmentState (mixedCut one)) owner (oldYieldCheck actual (mixedCut one)) of
    (_, leftChild, leftChildView) => case inactiveInsertFrame (fst fixtureDictionaries) (snd fixtureDictionaries) 2
      (passageRoot (reachedPassage actual)) rootForeign Root (passageComponent (reachedPassage actual))
      (segmentState (mixedCut one)) (mixedInserted one) owner (mixedRootCheck one) of
      (_, leftRoot, leftRootView) => case inactiveInsertFrame (fst fixtureDictionaries) (snd fixtureDictionaries) 2
        (passageRoot (reachedPassage actual)) rootForeign Root (passageComponent (reachedPassage actual))
        (oldFamily actual 0) (newFamily actual 0) owner (passageEarlyRoot (reachedPassage actual)) of
        (_, rightRoot, rightRootView) => case inactiveInsertFrame (fst fixtureDictionaries) (snd fixtureDictionaries) 2 5 childForeign
          (ChildOf 2) (smallComponent False) (newFamily actual 0) (newFamily actual 1) owner (insertEdge (passageNewPacket (reachedPassage actual))) of
          (_, rightChild, rightChildView) => pair (mixedInserted one) (newFamily actual 1) owner (trans leftRoot found)
            (trans rightChild (trans rightRoot (trans (sym leftChild) found)))
            (trans rightChildView (trans rightRootView (sym (trans leftRootView leftChildView))))
            (retainedBeginCheck recorded) (beginEdge (passageNewPacket (reachedPassage actual)))
  where
    0 childForeign : Not (the Nat 2 = 5)
    childForeign Refl impossible

    0 rootForeign : Not (2 = passageRoot (reachedPassage actual))
    rootForeign same = passageForeign (reachedPassage actual) (sym same)

    0 pair : (a, b : SystemState Nat Bool (\_ => Unit) Unit String) ->
      (owner : Fiber Nat Bool (\_ => Unit) Unit String) ->
      (0 left : lookupFiber @{fst fixtureDictionaries} 2 (registry a) = Just owner) ->
      (0 right : lookupFiber @{fst fixtureDictionaries} 2 (registry b) = Just owner) ->
      (0 view : targetFiber @{fst fixtureDictionaries} @{snd fixtureDictionaries} owner (registry b) =
        targetFiber @{fst fixtureDictionaries} @{snd fixtureDictionaries} owner (registry a)) ->
      (0 oldChecked : checkedApplyAction @{fst fixtureDictionaries} @{snd fixtureDictionaries}
        (LBegin 2) a = Just (LBeginTag, retainedOpened recorded)) ->
      (0 newChecked : checkedApplyAction @{fst fixtureDictionaries} @{snd fixtureDictionaries}
        (LBegin 2) b = Just (LBeginTag, newFamily actual 2)) ->
      (row : Fiber Nat Bool (\_ => Unit) Unit String ** begun : Fiber Nat Bool (\_ => Unit) Unit String **
        (lookupFiber @{fst fixtureDictionaries} 2 (registry a) = Just row,
         lookupFiber @{fst fixtureDictionaries} 2 (registry b) = Just row,
         NativeActionShape Nat Bool Unit String (\_ => Unit) (fst fixtureDictionaries) (snd fixtureDictionaries)
           (LBegin 2) a LBeginTag (MkRuntimeSnapshot (worldState a) (replaceEntries @{fst fixtureDictionaries} 2 begun (bindings (registry a)))),
         NativeActionShape Nat Bool Unit String (\_ => Unit) (fst fixtureDictionaries) (snd fixtureDictionaries)
           (LBegin 2) b LBeginTag (MkRuntimeSnapshot (worldState b) (replaceEntries @{fst fixtureDictionaries} 2 begun (bindings (registry b))))))
    pair (MkSystemState aw ac) (MkSystemState bw bc) owner left right view oldChecked newChecked =
      case pairedBeginShape (fst fixtureDictionaries) (snd fixtureDictionaries) 2
        aw bw ac bc owner left right view (retainedOpened recorded) (newFamily actual 2) oldChecked newChecked of
        (begun ** (oldShape, newShape)) => (owner ** begun ** (left, right, oldShape, newShape))

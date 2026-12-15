module DGamma.L2R80YieldFinishedRows

import Data.DPair
import Data.Fin
import Data.List
import Data.Maybe
import Decidable.Equality
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP4RuntimeBindings
import DGamma.L2R2SmallStates
import DGamma.L2R10OrdinalData
import DGamma.L2R11OpaqueCore
import DGamma.L2R12PacketContiguity
import DGamma.L2R14ActionShapes
import DGamma.L2R72RestoredPassage
import DGamma.L2R75NativeSegmentCut
import DGamma.L2R75MixedPacketCut
import DGamma.L2R75NativeRequests
import DGamma.L2R75CheckedReplay
import DGamma.L2R75MixedPacketRead
import DGamma.L2R79RetainedBeginFinish
import DGamma.L2R80YieldRootDistinct
import DGamma.L2R80YieldOrderedRows
import DGamma.L2R80PairYieldBegins
import DGamma.L2R80ReplaceOppositeHeads
import DGamma.L2R80YieldOrderQueries
import DGamma.L2R80OwnerFromReplacementRows
import DGamma.L2R80PairYieldFinishes

%default total
%unbound_implicits off

||| Apply paired Begin and Finish to the literal mixed and restored
||| equations, with one payload per owner update. The two heads remain
||| in opposite order on the two actual post-Finish registries.
export
0 yieldFinishedRows :
  {first, oldEnd, newEnd : SystemState Nat Bool (\_ => Unit) Unit String} ->
  {run : Transitions first oldEnd} -> {root : Nat} -> {comp : Component Bool (\_ => Unit) Unit String} ->
  {actual : RestoredPassage run root comp newEnd} -> (one : MixedPacketRead actual FZ) ->
  (recorded : RetainedBeginFinish (mixedCoreRest one)) ->
  (base : List (Binding Nat (\_ => Fiber Nat Bool (\_ => Unit) Unit String)) **
    (bindings (registry (retainedFinished recorded)) =
      Bind (passageRoot (reachedPassage actual)) (freshFiber (passageComponent (reachedPassage actual)) Root) ::
      Bind 5 (freshFiber (smallComponent False) (ChildOf 2)) :: base,
     bindings (registry (newFamily actual 3)) =
      Bind 5 (freshFiber (smallComponent False) (ChildOf 2)) ::
      Bind (passageRoot (reachedPassage actual)) (freshFiber (passageComponent (reachedPassage actual)) Root) :: base))
yieldFinishedRows {actual} one recorded = case pairYieldBegins one recorded of
  (owner ** begun ** (leftFound, rightFound, leftBegin, rightBegin)) =>
    case yieldOrderedRows one of
      (leftOrder, rightOrder) =>
        case move begun (bindings (registry (oldFamily actual 0))) of
          (moveLeft, moveRight) =>
            finish owner begun leftFound rightFound
              (cong snapshotBindings (nativeActionShapeSnapshot (retainedOpened recorded) (retainedBeginCheck recorded) leftBegin))
              (cong snapshotBindings (nativeActionShapeSnapshot (newFamily actual 2) (beginEdge (passageNewPacket (reachedPassage actual))) rightBegin))
              (trans (cong (replaceEntries @{fst fixtureDictionaries} 2 begun) leftOrder) moveLeft)
              (trans (cong (replaceEntries @{fst fixtureDictionaries} 2 begun) rightOrder) moveRight)
  where
    0 childForeign : Not (the Nat 2 = 5)
    childForeign Refl impossible

    0 move : (payload : Fiber Nat Bool (\_ => Unit) Unit String) ->
      (base : List (Binding Nat (\_ => Fiber Nat Bool (\_ => Unit) Unit String))) ->
      (replaceEntries @{fst fixtureDictionaries} 2 payload
        (Bind (passageRoot (reachedPassage actual)) (freshFiber (passageComponent (reachedPassage actual)) Root) ::
          Bind 5 (freshFiber (smallComponent False) (ChildOf 2)) :: base) =
        Bind (passageRoot (reachedPassage actual)) (freshFiber (passageComponent (reachedPassage actual)) Root) ::
          Bind 5 (freshFiber (smallComponent False) (ChildOf 2)) :: replaceEntries @{fst fixtureDictionaries} 2 payload base,
       replaceEntries @{fst fixtureDictionaries} 2 payload
        (Bind 5 (freshFiber (smallComponent False) (ChildOf 2)) ::
          Bind (passageRoot (reachedPassage actual)) (freshFiber (passageComponent (reachedPassage actual)) Root) :: base) =
        Bind 5 (freshFiber (smallComponent False) (ChildOf 2)) ::
          Bind (passageRoot (reachedPassage actual)) (freshFiber (passageComponent (reachedPassage actual)) Root) ::
          replaceEntries @{fst fixtureDictionaries} 2 payload base)
    move payload base = replaceOppositeHeads (fst fixtureDictionaries) 2 (passageRoot (reachedPassage actual)) 5
      (\same => passageForeign (reachedPassage actual) (sym same)) childForeign payload
      (freshFiber (passageComponent (reachedPassage actual)) Root) (freshFiber (smallComponent False) (ChildOf 2)) base

    0 finish : (owner, begun : Fiber Nat Bool (\_ => Unit) Unit String) ->
      (0 leftFound : lookupFiber @{fst fixtureDictionaries} 2 (registry (mixedInserted one)) = Just owner) ->
      (0 rightFound : lookupFiber @{fst fixtureDictionaries} 2 (registry (newFamily actual 1)) = Just owner) ->
      (0 leftReplaced : bindings (registry (retainedOpened recorded)) =
        replaceEntries @{fst fixtureDictionaries} 2 begun (bindings (registry (mixedInserted one)))) ->
      (0 rightReplaced : bindings (registry (newFamily actual 2)) =
        replaceEntries @{fst fixtureDictionaries} 2 begun (bindings (registry (newFamily actual 1)))) ->
      (0 leftMove : replaceEntries @{fst fixtureDictionaries} 2 begun (bindings (registry (mixedInserted one))) =
        Bind (passageRoot (reachedPassage actual)) (freshFiber (passageComponent (reachedPassage actual)) Root) ::
        Bind 5 (freshFiber (smallComponent False) (ChildOf 2)) ::
        replaceEntries @{fst fixtureDictionaries} 2 begun (bindings (registry (oldFamily actual 0)))) ->
      (0 rightMove : replaceEntries @{fst fixtureDictionaries} 2 begun (bindings (registry (newFamily actual 1))) =
        Bind 5 (freshFiber (smallComponent False) (ChildOf 2)) ::
        Bind (passageRoot (reachedPassage actual)) (freshFiber (passageComponent (reachedPassage actual)) Root) ::
        replaceEntries @{fst fixtureDictionaries} 2 begun (bindings (registry (oldFamily actual 0)))) ->
      (base : List (Binding Nat (\_ => Fiber Nat Bool (\_ => Unit) Unit String)) **
        (bindings (registry (retainedFinished recorded)) =
          Bind (passageRoot (reachedPassage actual)) (freshFiber (passageComponent (reachedPassage actual)) Root) ::
          Bind 5 (freshFiber (smallComponent False) (ChildOf 2)) :: base,
         bindings (registry (newFamily actual 3)) =
          Bind 5 (freshFiber (smallComponent False) (ChildOf 2)) ::
          Bind (passageRoot (reachedPassage actual)) (freshFiber (passageComponent (reachedPassage actual)) Root) :: base))
    finish owner begun leftFound rightFound leftReplaced rightReplaced leftMove rightMove =
      case yieldOrderQueries (fst fixtureDictionaries) (snd fixtureDictionaries) (passageRoot (reachedPassage actual)) 5
        (yieldRootDistinct one) Root (ChildOf 2) (passageComponent (reachedPassage actual)) (smallComponent False)
        (replaceEntries @{fst fixtureDictionaries} 2 begun (bindings (registry (oldFamily actual 0))))
        (registry (retainedOpened recorded)) (registry (newFamily actual 2))
        (trans leftReplaced leftMove) (trans rightReplaced rightMove) of
        (_, providers, values) =>
          case pairYieldFinishes (fst fixtureDictionaries) (snd fixtureDictionaries) 2 (retainedOpened recorded)
            (newFamily actual 2) (retainedFinished recorded) (newFamily actual 3) begun
            (ownerFromReplacementRows (fst fixtureDictionaries) 2 owner begun (registry (mixedInserted one))
              (registry (retainedOpened recorded)) leftFound leftReplaced)
            (ownerFromReplacementRows (fst fixtureDictionaries) 2 owner begun (registry (newFamily actual 1))
              (registry (newFamily actual 2)) rightFound rightReplaced)
            providers values (retainedNextCheck recorded) (finishEdge (passageNewPacket (reachedPassage actual))) of
            (finished ** (leftFinish, rightFinish)) =>
              case move finished (replaceEntries @{fst fixtureDictionaries} 2 begun (bindings (registry (oldFamily actual 0)))) of
                (leftFinal, rightFinal) =>
                  (replaceEntries @{fst fixtureDictionaries} 2 finished (replaceEntries @{fst fixtureDictionaries} 2 begun (bindings (registry (oldFamily actual 0)))) **
                    (trans (cong snapshotBindings (nativeActionShapeSnapshot (retainedFinished recorded) (retainedNextCheck recorded) leftFinish))
                       (trans (cong (replaceEntries @{fst fixtureDictionaries} 2 finished) (trans leftReplaced leftMove)) leftFinal),
                     trans (cong snapshotBindings (nativeActionShapeSnapshot (newFamily actual 3) (finishEdge (passageNewPacket (reachedPassage actual))) rightFinish))
                       (trans (cong (replaceEntries @{fst fixtureDictionaries} 2 finished) (trans rightReplaced rightMove)) rightFinal)))

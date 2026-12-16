module DGamma.L2R104OriginalActionWord

import Data.List
import Data.Maybe
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.L2R72PhysicalCut
import DGamma.L2R75NativeRequests
import DGamma.L2R93PacketEdgeDictionaries
import DGamma.L2R93PacketSlot
import DGamma.L2R100RelocatedTape
import DGamma.L2R101CursorControls
import DGamma.L2R104NativeActionWord
import DGamma.L2R104NativeActionAppend

%default total
%unbound_implicits off

||| Read the original labels around the cut from the supplied successful
||| result's exact pre-root request word and the actual late Root edge.
export
0 originalActionWord : {0 a, z : SystemState Nat Bool (\_ => Unit) Unit String} ->
  {0 original : Transitions a z} -> {0 root : Nat} -> {0 moving : Component Bool (\_ => Unit) Unit String} ->
  (birth : LocatedActionOccurrence (OInsert root Root moving) original) -> {0 k : Nat} ->
  (cut : PhysicalCut (beforeActionOccurrence birth) k) -> (run : RelocatedTape birth cut) ->
  (0 oldWord : nativeRequests (cutSuffix cut) = (OInsert 5 (ChildOf 2) (relocatedChild run), OInsertTag) :: cursorControls (Just OwnerBegin)) ->
  nativeActionWord original = nativeActionWord (cutPrefix cut) ++
    (OInsert 5 (ChildOf 2) (relocatedChild run) :: LBegin 2 :: LAdvance 2 :: ORetire 5 :: ORemove 5 ::
      OInsert root Root moving :: nativeActionWord (afterActionOccurrence birth))
originalActionWord {z} {root} {moving} birth cut run oldWord =
  trans (cong nativeActionWord (sym (originalSplice run)))
    (trans (nativeActionAppend (cutPrefix cut) (appendTransitions (cutSuffix cut) lateAndTail))
      (cong (nativeActionWord (cutPrefix cut) ++) (trans (nativeActionAppend (cutSuffix cut) lateAndTail)
        (cong2 (++) (cong (map fst) oldWord) lateWord))))
  where
    0 lateAndTail : Transitions (actionBeforeState birth) z
    lateAndTail = MoreTransitions (locatedTransition birth) (afterActionOccurrence birth)

    0 headWord : {0 x, y, z : SystemState Nat Bool (\_ => Unit) Unit String} ->
      (edge : Transition x y) -> (tail : Transitions y z) ->
      nativeActionWord (MoreTransitions edge tail) = transitionAction edge :: nativeActionWord tail
    headWord (Fired ne ke action tag checked) tail = Refl

    0 lateWord : nativeActionWord lateAndTail = OInsert root Root moving :: nativeActionWord (afterActionOccurrence birth)
    lateWord = trans (headWord (locatedTransition birth) (afterActionOccurrence birth))
      (cong (:: nativeActionWord (afterActionOccurrence birth)) (locatedAction birth))

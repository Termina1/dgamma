module DGamma.L2R109RelocatedActionAtOrChild

import Data.DPair
import Data.List
import Data.Maybe
import Decidable.Equality
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP4RuntimeBindings
import DGamma.L2R72PhysicalCut
import DGamma.L2R75NativeRequests
import DGamma.L2R104OriginSlot
import DGamma.L2R108OldRequestWord
import DGamma.L2R108ReachedCore
import DGamma.L2R109ReplayedSuffix
import DGamma.L2R109WholeRelocation
import DGamma.L2R104WordAt
import DGamma.L2R104NativeActionWord
import DGamma.L2R104NativeActionLength
import DGamma.L2R109RotatedActionAtOrChild
import DGamma.L2R109OriginalWholeRequests
import DGamma.L2R109ReachedWholeRequests
import DGamma.L2R109RequestLength

%default total
%unbound_implicits off

||| Everywhere except k+1, the permutation retains the full native action,
||| including the moved Root or any exterior insertion and its payload.
export
0 relocatedActionAtOrChild : {name, key, world, error : Type} -> {value : key -> Type} ->
  {0 a, z : SystemState name key value world error} -> {0 tape : Transitions a z} ->
  {owner, child, root : name} -> {moving : Component key value world error} ->
  (birth : LocatedActionOccurrence (OInsert root Root moving) tape) -> {0 k : Nat} ->
  (cut : PhysicalCut (beforeActionOccurrence birth) k) ->
  {0 prior : DGamma.CP3.AvailabilityTrace name key world error value (beforeActionOccurrence birth)} ->
  (run : WholeRelocation owner child root moving birth cut prior) ->
  (slot : Nat) -> Either
    (wordAt (originSlot k slot) (nativeActionWord tape) = wordAt slot (nativeActionWord (wholeTape run)))
    (slot = k + 1)
relocatedActionAtOrChild {name} {key} {world} {error} {value} {tape} {owner} {child} {root} {moving} birth {k} cut run slot =
  case originalWholeRequests birth cut run of
    (comp ** oldWord) => case rotatedActionAtOrChild (nativeActionWord (cutPrefix cut))
        (OInsert child (ChildOf owner) comp) (OInsert child (ChildOf owner) (selectedChild (movedCore run)))
        (LBegin owner) (LAdvance owner) (ORetire child) (ORemove child) (OInsert root Root moving)
        (nativeActionWord (afterActionOccurrence birth)) slot of
      Left same => Left (trans (cong2 wordAt (cong (\n => originSlot n slot) (sym prefixCount))
        (trans (cong (map fst) oldWord) (mapOld comp (nativeRequests (cutPrefix cut)))))
        (trans same (sym (cong (wordAt slot) (trans (cong (map fst) (reachedWholeRequests birth cut run))
          (mapNew (nativeRequests (cutPrefix cut))))))))
      Right childAt => Right (trans childAt (cong (+ 1) prefixCount))
  where
    0 prefixCount : length (nativeActionWord (cutPrefix cut)) = k
    prefixCount = trans (nativeActionLength (cutPrefix cut)) (cutCount cut)

    0 mapOld : (comp : Component key value world error) -> (front : List (Action name key value world error, RuleTag)) ->
      map fst (front ++ (oldRequestWord owner child comp ++ (OInsert root Root moving, transitionTag (locatedTransition birth)) :: nativeRequests (afterActionOccurrence birth))) =
      map fst front ++ (OInsert child (ChildOf owner) comp :: LBegin owner :: LAdvance owner :: ORetire child :: ORemove child ::
        OInsert root Root moving :: nativeActionWord (afterActionOccurrence birth))
    mapOld comp [] = Refl
    mapOld comp (req :: front) = cong (fst req ::) (mapOld comp front)

    0 mapNew : (front : List (Action name key value world error, RuleTag)) ->
      map fst (front ++ ((OInsert root Root moving, OInsertTag) :: oldRequestWord owner child (selectedChild (movedCore run)) ++ nativeRequests (afterActionOccurrence birth))) =
      map fst front ++ (OInsert root Root moving :: OInsert child (ChildOf owner) (selectedChild (movedCore run)) :: LBegin owner :: LAdvance owner ::
        ORetire child :: ORemove child :: nativeActionWord (afterActionOccurrence birth))
    mapNew [] = Refl
    mapNew (req :: front) = cong (fst req ::) (mapNew front)

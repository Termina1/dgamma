module DGamma.L2R81AnchoredGapDistance

import Data.List
import Data.List.Elem
import Data.Maybe
import Data.Nat
import Decidable.Decidable
import Decidable.Equality
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP3
import DGamma.CP5AvailabilityAwarePlacement
import DGamma.L2R3ForcedClosure
import DGamma.L2R5RootCatalog
import DGamma.L2R6Anchors
import DGamma.L2R6ForcedScan
import DGamma.L2R74MinusGap

%default total
%unbound_implicits off

||| Only the anchored branch measures distance. With the same observed
||| anchor and target and a non-saturating subtraction, the entire
||| positive crossing width is recovered in the selected coordinate.
export
0 anchoredGapDistance : {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, oldEnd, newEnd : SystemState name key value world error} ->
  {old : Transitions first oldEnd} -> {new : Transitions first newEnd} -> (ne : DecEq name) -> (ke : DecEq key) ->
  (left : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value old) ->
  (right : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value new) ->
  (cut, extra, anchor : Nat) -> (0 leftSeen : anchorOf ne ke left (cut + S extra) = Just anchor) ->
  (0 rightSeen : anchorOf ne ke right cut = Just anchor) ->
  (0 sameTarget : targetPosition ne ke left (cut + S extra) = targetPosition ne ke right cut) ->
  (0 within : LTE (targetPosition ne ke right cut) cut) ->
  (LT (rootDistance ne ke right cut) (rootDistance ne ke left (cut + S extra)),
   rootDistance ne ke left (cut + S extra) = rootDistance ne ke right cut + S extra)
anchoredGapDistance ne ke left right cut extra anchor leftSeen rightSeen sameTarget within =
  rewrite leftSeen in rewrite rightSeen in rewrite sameTarget in
  (replace {p = LTE (S (minus cut (targetPosition ne ke right cut)))} (sym gap)
    (replace {p = LTE (S (minus cut (targetPosition ne ke right cut)))}
      (plusSuccRightSucc (minus cut (targetPosition ne ke right cut)) extra)
      (LTESucc (lteAddRight (minus cut (targetPosition ne ke right cut))))), gap)
  where
    0 gap : minus (cut + S extra) (targetPosition ne ke right cut) = minus cut (targetPosition ne ke right cut) + S extra
    gap = minusGap cut (targetPosition ne ke right cut) (S extra) within

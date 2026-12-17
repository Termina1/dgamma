module DGamma.L2R109ReachedWholeRequests

import Data.DPair
import Data.List
import Data.Maybe
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.L2R72PhysicalCut
import DGamma.L2R75NativeRequests
import DGamma.L2R75NativeRequestsAppend
import DGamma.L2R101RequestHead
import DGamma.L2R108NativeDecisions
import DGamma.L2R108OldRequestWord
import DGamma.L2R108RelocationStart
import DGamma.L2R108ReachedCore
import DGamma.L2R109OriginalAtCut
import DGamma.L2R109ReplayedSuffix
import DGamma.L2R109WholeRelocation

%default total
%unbound_implicits off

||| The reached word is read off the physically spliced runtime tape,
||| including the actual replayed suffix (shown to have the original word).
export
0 reachedWholeRequests : {name, key, world, error : Type} -> {value : key -> Type} ->
  {0 a, z : SystemState name key value world error} -> {0 tape : Transitions a z} ->
  {owner, child, root : name} -> {moving : Component key value world error} ->
  (birth : LocatedActionOccurrence (OInsert root Root moving) tape) -> {0 k : Nat} ->
  (cut : PhysicalCut (beforeActionOccurrence birth) k) ->
  {0 prior : DGamma.CP3.AvailabilityTrace name key world error value (beforeActionOccurrence birth)} ->
  (run : WholeRelocation owner child root moving birth cut prior) ->
  nativeRequests (wholeTape run) = nativeRequests (cutPrefix cut) ++
    ((OInsert root Root moving, OInsertTag) :: oldRequestWord owner child (selectedChild (movedCore run)) ++ nativeRequests (afterActionOccurrence birth))
reachedWholeRequests birth cut run =
  trans (cong nativeRequests (wholeSplice run))
    (trans (nativeRequestsAppend (cutPrefix cut) (appendTransitions (reachedCore (movedCore run)) (suffixTape (continued run))))
      (cong (nativeRequests (cutPrefix cut) ++) (trans
        (nativeRequestsAppend (reachedCore (movedCore run)) (suffixTape (continued run)))
        (cong2 (++) (reachedRequests (movedCore run)) (sym (suffixSameWord (continued run)))))))

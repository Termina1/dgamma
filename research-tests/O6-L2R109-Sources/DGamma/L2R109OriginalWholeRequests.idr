module DGamma.L2R109OriginalWholeRequests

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
import DGamma.L2R108EmptyPayload
import DGamma.L2R108OriginalWord
import DGamma.L2R108OldRequestWord
import DGamma.L2R108RelocationStart
import DGamma.L2R108ReachedCore
import DGamma.L2R109OriginalAtCut
import DGamma.L2R109ReplayedSuffix
import DGamma.L2R109WholeRelocation

%default total
%unbound_implicits off

||| The original requests come from the physical original split, not from
||| regenerating the selected packet. Keep its actual component separate.
export
0 originalWholeRequests : {name, key, world, error : Type} -> {value : key -> Type} ->
  {0 a, z : SystemState name key value world error} -> {0 tape : Transitions a z} ->
  {owner, child, root : name} -> {moving : Component key value world error} ->
  (birth : LocatedActionOccurrence (OInsert root Root moving) tape) -> {0 k : Nat} ->
  (cut : PhysicalCut (beforeActionOccurrence birth) k) ->
  {0 prior : DGamma.CP3.AvailabilityTrace name key world error value (beforeActionOccurrence birth)} ->
  (run : WholeRelocation owner child root moving birth cut prior) ->
  (comp : Component key value world error ** nativeRequests tape = nativeRequests (cutPrefix cut) ++
    (oldRequestWord owner child comp ++ (OInsert root Root moving, transitionTag (locatedTransition birth)) :: nativeRequests (afterActionOccurrence birth)))
originalWholeRequests {owner} {child} {root} {moving} birth cut run =
  case originalWord (originalCells (start (movedCore run))) of
    Element comp why => (comp ** trans (cong nativeRequests (sym (originalAtCut birth cut)))
      (trans (nativeRequestsAppend (cutPrefix cut) (appendTransitions (cutSuffix cut)
        (MoreTransitions (locatedTransition birth) (afterActionOccurrence birth))))
        (cong (nativeRequests (cutPrefix cut) ++) (trans
          (nativeRequestsAppend (cutSuffix cut) (MoreTransitions (locatedTransition birth) (afterActionOccurrence birth)))
          (cong2 (++) (fst why) (trans (requestHead (locatedTransition birth) (afterActionOccurrence birth))
            (cong (\op => (op, transitionTag (locatedTransition birth)) :: nativeRequests (afterActionOccurrence birth)) (locatedAction birth))))))))

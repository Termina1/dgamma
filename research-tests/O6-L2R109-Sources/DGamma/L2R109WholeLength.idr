module DGamma.L2R109WholeLength

import Data.DPair
import Data.List
import Data.Maybe
import Data.Nat
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.Coeffects
import DGamma.CP4RuntimeBindings
import DGamma.L2R109ReplayedSuffix
import DGamma.L2R72PhysicalCut
import DGamma.L2R75NativeRequests
import DGamma.L2R108OldRequestWord
import DGamma.L2R108ReachedCore
import DGamma.L2R109WholeRelocation
import DGamma.L2R109OriginalWholeRequests
import DGamma.L2R109ReachedWholeRequests
import DGamma.L2R109RequestLength

%default total
%unbound_implicits off

||| One six-cell permutation and one reached cell per admitted old suffix
||| cell preserve the exact physical length of the whole trace.
export
0 wholeLength : {name, key, world, error : Type} -> {value : key -> Type} ->
  {0 a, z : SystemState name key value world error} -> {0 tape : Transitions a z} ->
  {owner, child, root : name} -> {moving : Component key value world error} ->
  (birth : LocatedActionOccurrence (OInsert root Root moving) tape) -> {0 k : Nat} ->
  (cut : PhysicalCut (beforeActionOccurrence birth) k) ->
  {0 prior : DGamma.CP3.AvailabilityTrace name key world error value (beforeActionOccurrence birth)} ->
  (run : WholeRelocation owner child root moving birth cut prior) ->
  transitionCount tape = transitionCount (wholeTape run)
wholeLength {name} {key} {world} {error} {value} {tape} {owner} {child} {root} {moving} birth cut run =
  case originalWholeRequests birth cut run of
    (comp ** oldWord) => trans (sym (requestLength tape)) (trans (cong length oldWord)
      (trans (sameLength comp (nativeRequests (cutPrefix cut)))
        (trans (sym (cong length (reachedWholeRequests birth cut run))) (requestLength (wholeTape run)))))
  where
    0 sameLength : (comp : Component key value world error) -> (front : List (Action name key value world error, RuleTag)) ->
      length (front ++ (oldRequestWord owner child comp ++ (OInsert root Root moving, transitionTag (locatedTransition birth)) :: nativeRequests (afterActionOccurrence birth))) =
      length (front ++ ((OInsert root Root moving, OInsertTag) :: oldRequestWord owner child (selectedChild (movedCore run)) ++ nativeRequests (afterActionOccurrence birth)))
    sameLength comp [] = Refl
    sameLength comp (_ :: rest) = cong S (sameLength comp rest)

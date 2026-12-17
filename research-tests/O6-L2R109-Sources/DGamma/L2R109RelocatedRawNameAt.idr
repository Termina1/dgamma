module DGamma.L2R109RelocatedRawNameAt

import Data.DPair
import Data.List
import Data.Maybe
import Decidable.Equality
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP4RuntimeBindings
import DGamma.CP5UniqueRawNameInsertions
import DGamma.L2R72PhysicalCut
import DGamma.L2R75NativeRequests
import DGamma.L2R104OriginSlot
import DGamma.L2R108OldRequestWord
import DGamma.L2R108ReachedCore
import DGamma.L2R109ReplayedSuffix
import DGamma.L2R109WholeRelocation
import DGamma.L2R104WordAt
import DGamma.L2R104RotatedWordAt
import DGamma.L2R109OriginalWholeRequests
import DGamma.L2R109ReachedWholeRequests
import DGamma.L2R109RequestLength
import DGamma.L2R109RawRequestName
import DGamma.L2R109RawAtRequests

%default total
%unbound_implicits off

||| The authoritative slot permutation preserves every insertion-name
||| observation. No equality of the old/reached component payloads is used.
export
0 relocatedRawNameAt : {name, key, world, error : Type} -> {value : key -> Type} ->
  {0 a, z : SystemState name key value world error} -> {0 tape : Transitions a z} ->
  {owner, child, root : name} -> {moving : Component key value world error} ->
  (birth : LocatedActionOccurrence (OInsert root Root moving) tape) -> {0 k : Nat} ->
  (cut : PhysicalCut (beforeActionOccurrence birth) k) ->
  {0 prior : DGamma.CP3.AvailabilityTrace name key world error value (beforeActionOccurrence birth)} ->
  (run : WholeRelocation owner child root moving birth cut prior) ->
  (slot : Nat) -> rawInsertionNameAt name key world error value (originSlot k slot) tape =
    rawInsertionNameAt name key world error value slot (wholeTape run)
relocatedRawNameAt {name} {key} {world} {error} {value} {tape} {owner} {child} {root} {moving} birth {k} cut run slot =
  case originalWholeRequests birth cut run of
    (comp ** oldWord) => trans (rawAtRequests tape (originSlot k slot)) (trans
      (cong (fromMaybe Nothing) (trans
        (cong2 wordAt (cong (\n => originSlot n slot) (sym (trans (requestLength (cutPrefix cut)) (cutCount cut)))) (cong (map rawRequestName) oldWord))
        (trans (rotate comp (nativeRequests (cutPrefix cut)) slot)
          (cong (wordAt slot) (sym (cong (map rawRequestName) (reachedWholeRequests birth cut run)))))))
      (sym (rawAtRequests (wholeTape run) slot)))
  where
    0 rotate : (comp : Component key value world error) -> (front : List (Action name key value world error, RuleTag)) -> (i : Nat) ->
      wordAt (originSlot (length front) i) (map rawRequestName (front ++ (oldRequestWord owner child comp ++
        (OInsert root Root moving, transitionTag (locatedTransition birth)) :: nativeRequests (afterActionOccurrence birth)))) =
      wordAt i (map rawRequestName (front ++ ((OInsert root Root moving, OInsertTag) ::
        oldRequestWord owner child (selectedChild (movedCore run)) ++ nativeRequests (afterActionOccurrence birth))))
    rotate comp [] i = rotatedWordAt [] (Just child) Nothing Nothing Nothing Nothing (Just root)
      (map rawRequestName (nativeRequests (afterActionOccurrence birth))) i
    rotate comp (_ :: _) Z = Refl
    rotate comp (_ :: rest) (S i) = rotate comp rest i

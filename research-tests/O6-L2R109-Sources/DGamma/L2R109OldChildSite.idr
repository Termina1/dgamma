module DGamma.L2R109OldChildSite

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
import DGamma.L2R104WordAt
import DGamma.L2R72PhysicalCut
import DGamma.L2R75NativeRequests
import DGamma.L2R108OldRequestWord
import DGamma.L2R108ReachedCore
import DGamma.L2R109WholeRelocation
import DGamma.L2R109OriginalWholeRequests
import DGamma.L2R109LocateSplicedRequest

%default total
%unbound_implicits off

||| Locate this actual native edge in the whole original tape.
export
0 oldChildSite : {name, key, world, error : Type} -> {value : key -> Type} ->
  {0 a, z : SystemState name key value world error} -> {0 tape : Transitions a z} ->
  {owner, child, root : name} -> {moving : Component key value world error} ->
  (birth : LocatedActionOccurrence (OInsert root Root moving) tape) -> {0 k : Nat} ->
  (cut : PhysicalCut (beforeActionOccurrence birth) k) ->
  {0 prior : DGamma.CP3.AvailabilityTrace name key world error value (beforeActionOccurrence birth)} ->
  (run : WholeRelocation owner child root moving birth cut prior) ->
  (comp : Component key value world error ** (site : LocatedActionOccurrence (OInsert child (ChildOf owner) comp) tape ** locatedActionOrdinal site = k))
oldChildSite {tape} {owner} {child} {root} {moving} birth {k} cut run = case originalWholeRequests birth cut run of
  (comp ** word) => (comp ** close comp word)
  where
    0 close : (comp : Component key value world error) ->
      (0 word : nativeRequests tape = nativeRequests (cutPrefix cut) ++ (oldRequestWord owner child comp ++ (OInsert root Root moving, transitionTag (locatedTransition birth)) :: nativeRequests (afterActionOccurrence birth))) ->
      (site : LocatedActionOccurrence (OInsert child (ChildOf owner) comp) tape ** locatedActionOrdinal site = k)
    close comp word = case locateSplicedRequest tape (cutPrefix cut)
      (oldRequestWord owner child comp ++ (OInsert root Root moving, transitionTag (locatedTransition birth)) :: nativeRequests (afterActionOccurrence birth))
      (cutCount cut) 0 (OInsert child (ChildOf owner) comp) OInsertTag word Refl of
      (site ** atZero) => (site ** trans atZero (plusZeroRightNeutral k))

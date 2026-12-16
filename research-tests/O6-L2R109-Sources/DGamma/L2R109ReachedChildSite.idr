module DGamma.L2R109ReachedChildSite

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
import DGamma.L2R109ReachedWholeRequests
import DGamma.L2R109LocateSplicedRequest

%default total
%unbound_implicits off

||| Locate this actual native edge in the whole reached tape.
export
0 reachedChildSite : {name, key, world, error : Type} -> {value : key -> Type} ->
  {0 a, z : SystemState name key value world error} -> {0 tape : Transitions a z} ->
  {owner, child, root : name} -> {moving : Component key value world error} ->
  (birth : LocatedActionOccurrence (OInsert root Root moving) tape) -> {0 k : Nat} ->
  (cut : PhysicalCut (beforeActionOccurrence birth) k) ->
  {0 prior : DGamma.CP3.AvailabilityTrace name key world error value (beforeActionOccurrence birth)} ->
  (run : WholeRelocation owner child root moving birth cut prior) ->
  (site : LocatedActionOccurrence (OInsert child (ChildOf owner) (selectedChild (movedCore run))) (wholeTape run) ** locatedActionOrdinal site = k + 1)
reachedChildSite {tape} {owner} {child} {root} {moving} birth {k} cut run =
  locateSplicedRequest (wholeTape run) (cutPrefix cut)
      ((OInsert root Root moving, OInsertTag) :: oldRequestWord owner child (selectedChild (movedCore run)) ++ nativeRequests (afterActionOccurrence birth))
      (cutCount cut) 1 (OInsert child (ChildOf owner) (selectedChild (movedCore run))) OInsertTag (reachedWholeRequests birth cut run) Refl

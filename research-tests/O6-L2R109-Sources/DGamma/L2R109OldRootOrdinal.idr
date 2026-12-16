module DGamma.L2R109OldRootOrdinal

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
import DGamma.L2R18ReleaseInterval
import DGamma.L2R108EmptyPayload
import DGamma.L2R108OriginalWord
import DGamma.L2R108RelocationStart
import DGamma.L2R109RequestLength

%default total
%unbound_implicits off

||| The supplied located late Root is precisely five physical cells
||| after the chosen cut in the original tape.
export
0 oldRootOrdinal : {name, key, world, error : Type} -> {value : key -> Type} ->
  {0 a, z : SystemState name key value world error} -> {0 tape : Transitions a z} ->
  {owner, child, root : name} -> {moving : Component key value world error} ->
  (birth : LocatedActionOccurrence (OInsert root Root moving) tape) -> {0 k : Nat} ->
  (cut : PhysicalCut (beforeActionOccurrence birth) k) ->
  {0 prior : DGamma.CP3.AvailabilityTrace name key world error value (beforeActionOccurrence birth)} ->
  (run : WholeRelocation owner child root moving birth cut prior) ->
  locatedActionOrdinal birth = k + 5
oldRootOrdinal birth {k} cut run =
  case originalWord (originalCells (start (movedCore run))) of
    Element comp why => trans (cong transitionCount (sym (cutSplit cut)))
      (trans (releaseAppendCount (cutPrefix cut) (cutSuffix cut))
        (trans (cong (+ transitionCount (cutSuffix cut)) (cutCount cut))
          (cong (k +) (trans (sym (requestLength (cutSuffix cut))) (cong length (fst why))))))

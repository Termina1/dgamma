module DGamma.L2R109SelectedCatalogRank

import Data.DPair
import Data.List
import Data.Maybe
import Data.Nat
import Decidable.Equality
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP4RuntimeBindings
import DGamma.CP5AvailabilityAwarePlacement
import DGamma.L2R5RootCatalog
import DGamma.L2R72PhysicalCut
import DGamma.L2R72ResearchTrail
import DGamma.L2R75NativeRequests
import DGamma.L2R108OldRequestWord
import DGamma.L2R108ReachedCore
import DGamma.L2R109ReplayedSuffix
import DGamma.L2R109WholeRelocation
import DGamma.L2R109CatalogRequests
import DGamma.L2R101SelectedAtSpliceRank
import DGamma.L2R109WholeCatalogSections

%default total
%unbound_implicits off

||| At the same catalog rank (the actual common prefix's number of Root
||| births), read the late Root and its corresponding early Root.
export
0 selectedCatalogRank : {name, key, world, error : Type} -> {value : key -> Type} ->
  {0 a, z : SystemState name key value world error} -> {0 tape : Transitions a z} ->
  {owner, child, root : name} -> {moving : Component key value world error} ->
  (birth : LocatedActionOccurrence (OInsert root Root moving) tape) -> {0 k : Nat} ->
  (cut : PhysicalCut (beforeActionOccurrence birth) k) ->
  {0 prior : DGamma.CP3.AvailabilityTrace name key world error value (beforeActionOccurrence birth)} ->
  (run : WholeRelocation owner child root moving birth cut prior) ->
  (oldTrail : DGamma.CP3.AvailabilityTrace name key world error value tape) ->
  (head' (drop (length (catalogRequests 0 (nativeRequests (cutPrefix cut)))) (scanRootCatalog 0 (researchTrail oldTrail))) = Just (MkRootCatalogEntry (k + 5) root moving),
   head' (drop (length (catalogRequests 0 (nativeRequests (cutPrefix cut)))) (scanRootCatalog 0 (researchTrail (wholeAvailability run)))) = Just (MkRootCatalogEntry k root moving))
selectedCatalogRank {root} {moving} birth {k} cut run oldTrail =
  case wholeCatalogSections birth cut run oldTrail of
    (old, reached) =>
      (trans (cong (\rows => head' (drop (length (catalogRequests 0 (nativeRequests (cutPrefix cut)))) rows)) old)
        (selectedAtSpliceRank (catalogRequests 0 (nativeRequests (cutPrefix cut))) (MkRootCatalogEntry (k + 5) root moving) (catalogRequests (k + 6) (nativeRequests (afterActionOccurrence birth)))),
       trans (cong (\rows => head' (drop (length (catalogRequests 0 (nativeRequests (cutPrefix cut)))) rows)) reached)
        (selectedAtSpliceRank (catalogRequests 0 (nativeRequests (cutPrefix cut))) (MkRootCatalogEntry k root moving) (catalogRequests (k + 6) (nativeRequests (afterActionOccurrence birth)))))

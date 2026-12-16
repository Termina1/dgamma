module DGamma.L2R110ScannerCatalogSections

import Data.List
import Decidable.Equality
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP4RuntimeBindings
import DGamma.CP5AvailabilityAwarePlacement
import DGamma.L2R5RootCatalog
import DGamma.L2R26WordBirth
import DGamma.L2R72PhysicalCut
import DGamma.L2R72ResearchTrail
import DGamma.L2R75NativeRequests
import DGamma.L2R109CatalogRequests
import DGamma.L2R108ReachedCore
import DGamma.L2R109ReplayedSuffix
import DGamma.L2R109WholeRelocation
import DGamma.L2R109WholeCatalogSections
import DGamma.L2R110CatalogOnNative

%default total
%unbound_implicits off

||| Reveal the shared catalog prefix as the scanner's literal cut-prefix
||| catalog. The selected positions are measured by the real cut count.
export
0 scannerCatalogSections : {name, key, world, error : Type} -> {value : key -> Type} ->
  {a, z : SystemState name key value world error} -> {0 tape : Transitions a z} ->
  {owner, child, root : name} -> {moving : Component key value world error} ->
  (birth : LocatedActionOccurrence (OInsert root Root moving) tape) -> {k : Nat} ->
  (cut : PhysicalCut (beforeActionOccurrence birth) k) ->
  {0 prior : DGamma.CP3.AvailabilityTrace name key world error value (beforeActionOccurrence birth)} ->
  (run : WholeRelocation owner child root moving birth cut prior) ->
  (orig : DGamma.CP3.AvailabilityTrace name key world error value tape) ->
  (scanRootCatalog 0 (researchTrail orig) = scanRootCatalog 0 (nativeTrailOfChain (cutPrefix cut)) ++
    MkRootCatalogEntry (transitionCount (cutPrefix cut) + 5) root moving :: catalogRequests (k + 6) (nativeRequests (afterActionOccurrence birth)),
   scanRootCatalog 0 (researchTrail (wholeAvailability run)) = scanRootCatalog 0 (nativeTrailOfChain (cutPrefix cut)) ++
    MkRootCatalogEntry (transitionCount (cutPrefix cut)) root moving :: catalogRequests (k + 6) (nativeRequests (afterActionOccurrence birth)))
scannerCatalogSections {name} {key} {world} {error} {value} {root} {moving} birth {k} cut run orig =
  case wholeCatalogSections birth cut run orig of
    (old, reached) => (trans old (moveCount (cong (+ 5) (sym (cutCount cut)))), trans reached (moveCount (sym (cutCount cut))))
  where
    0 moveCount : {i, j : Nat} -> (0 step : i = j) ->
      catalogRequests 0 (nativeRequests (cutPrefix cut)) ++
        MkRootCatalogEntry i root moving :: catalogRequests (k + 6) (nativeRequests (afterActionOccurrence birth)) =
      scanRootCatalog 0 (nativeTrailOfChain (cutPrefix cut)) ++
        MkRootCatalogEntry j root moving :: catalogRequests (k + 6) (nativeRequests (afterActionOccurrence birth))
    moveCount step = cong2 (\rows, slot => rows ++ MkRootCatalogEntry slot root moving :: catalogRequests (k + 6) (nativeRequests (afterActionOccurrence birth)))
      (sym (catalogOnNative (cutPrefix cut) 0)) step

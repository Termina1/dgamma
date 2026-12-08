module DGamma.L2R30RootRouteEvidence

import Builtin
import Prelude.Basics
import Prelude.Types
import Prelude.Interfaces
import Prelude.EqOrd
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP3
import DGamma.CP5AvailabilityAwarePlacement
import DGamma.L2R5RootCatalog
import DGamma.L2R6ForcedScan
import DGamma.L2R6Anchors
import DGamma.L2R7PlacedCoverage
import DGamma.L2R8NativeWords
import DGamma.L2R21Episode
import DGamma.L2R21Grammar
import DGamma.L2R20RetireScans
import DGamma.L2R23SelectedMaximum
import DGamma.L2R26WordBirth
import DGamma.L2R27ReleaseMaximum
import DGamma.L2R30ReleaseRoutes
import Data.List
import Data.List.Elem
import Data.Maybe
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

||| Exact consecutive native root positions from the actual checked suffix
||| inventory. The proof of correspondence is separate from this fold.
public export
rootSpecCatalog : {name, key, world, error : Type} -> {value : key -> Type} ->
  Nat -> List (name, Component key value world error) -> List (RootCatalogEntry name key world error value)
rootSpecCatalog offset [] = []
rootSpecCatalog offset ((root, comp) :: tail) = MkRootCatalogEntry offset root comp :: rootSpecCatalog (S offset) tail

||| Birth-only route => exact catalog AND no removals, at arbitrary
||| observing component, start ordinal and cutoff. Derived from the edges.
export
0 rootRouteScans : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {roots : List (name, Component key value world error)} ->
  {source, final : SystemState name key value world error} ->
  (reader : DecEq name) -> (keys : DecEq key) -> (observe : Component key value world error) -> (offset, bound : Nat) ->
  (route : RootRoute {name} {key} {world} {error} {value} ne ke roots source final) ->
  (scanRootCatalog offset (nativeTrailOfChain (rootRouteTrace route)) = rootSpecCatalog offset roots,
   scanReleaseOrdinals reader keys observe offset bound (nativeTrailOfChain (rootRouteTrace route)) = [])
rootRouteScans reader keys observe offset bound RootsDone = (Refl, Refl)
rootRouteScans reader keys observe offset bound (RootStep root comp native tail) =
  case rootRouteScans reader keys observe (S offset) bound tail of
    (catalog, quiet) => (cong (MkRootCatalogEntry offset root comp ::) catalog,
      rewrite andNever (offset < bound) in quiet)
  where
    0 andNever : (b : Bool) -> b && False = False
    andNever False = Refl
    andNever True = Refl

||| The actual root-only tail preserves owner installation at every cut.
||| No target activity is inferred from formation of an ordered catalog.
export
0 installedOverRootRoute : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (owner : name) -> {roots : List (name, Component key value world error)} ->
  {source, final : SystemState name key value world error} ->
  (route : RootRoute {name} {key} {world} {error} {value} ne ke roots source final) ->
  (0 ready : installedAt @{ne} owner source = True) ->
  InstalledTrace name key world error value ne ke owner (rootRouteTrace route)
installedOverRootRoute ne ke owner RootsDone ready = InstalledEnd ready
installedOverRootRoute ne ke owner {source} (RootStep {middle} root comp checked tail) ready =
  InstalledStep (OInsert root Root comp) OInsertTag checked (rootRouteTrace tail) ready
    (installedOverRootRoute ne ke owner tail (installedAfterNonLife ne ke owner (OInsert root Root comp) OInsertTag source middle Refl checked ready))

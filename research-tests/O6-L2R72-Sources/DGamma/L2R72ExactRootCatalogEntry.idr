module DGamma.L2R72ExactRootCatalogEntry

import Data.List
import Data.List.Elem
import Data.Maybe
import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5AvailabilityAwarePlacement
import DGamma.L2R4OrdinalObservation
import DGamma.L2R5RootCatalog
import DGamma.Metatheory

%default total
%unbound_implicits off

||| Identify the catalog entry by the actual occurrence, not by equality
||| of component functions or by name search on a possibly reused name.
export
0 exactRootCatalogEntry : {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, last : SystemState name key value world error} -> {run : Transitions first last} ->
  (trail : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value run) ->
  (root : name) -> (comp : Component key value world error) -> (slot : Nat) ->
  (birth : LocatedActionOccurrence (OInsert root Root comp) run) ->
  (0 exact : locatedActionOrdinal birth = slot) ->
  Elem (MkRootCatalogEntry slot root comp) (scanRootCatalog 0 trail)
exactRootCatalogEntry {name} {key} {world} {error} {value} trail root comp slot birth exact =
  unpack (scanRootLookupComplete 0 trail (locatedActionOrdinal birth) root comp (occurrenceObserved birth))
  where
    0 unpack : RootCatalogContains name key world error value (scanRootCatalog 0 trail)
      (locatedActionOrdinal birth) (OInsert root Root comp) -> Elem (MkRootCatalogEntry slot root comp) (scanRootCatalog 0 trail)
    unpack (MkRootCatalogContains (MkRootCatalogEntry ordinal actor payload) member found label) =
      case label of
        Refl => replace {p = \n => Elem (MkRootCatalogEntry n root comp) (scanRootCatalog 0 trail)} (trans found exact) member

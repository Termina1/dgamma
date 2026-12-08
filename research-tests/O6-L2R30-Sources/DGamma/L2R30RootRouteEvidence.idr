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

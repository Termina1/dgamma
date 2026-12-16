module DGamma.L2R74NativeCatalogLex

import Data.List
import Data.Vect
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP5AvailabilityAwarePlacement
import DGamma.L2R5RootCatalog
import DGamma.L2R6Anchors
import DGamma.L2R18PhaseLexMove

%default total
%unbound_implicits off

||| Genuine numerical lex descent on two native tapes. Order and every
||| coordinate are pinned to the generated catalog's rootDistance list.
||| No adjacency, legal passage geometry or phase conclusion is encoded.
public export
record NativeCatalogLex {name, key, world, error : Type} {value : key -> Type}
  (ne : DecEq name) (ke : DecEq key)
  {initial, oldEnd, newEnd : SystemState name key value world error}
  {old : Transitions initial oldEnd} {new : Transitions initial newEnd}
  (oldTrail : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value old)
  (newTrail : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value new)
  (selected : name) where
  constructor MkNativeCatalogLex
  lexCount : Nat
  lexOrder : Vect lexCount name
  lexOld : Vect lexCount Nat
  lexNew : Vect lexCount Nat
  0 lexOldOrder : toList lexOrder = map catalogRoot (scanRootCatalog 0 oldTrail)
  0 lexNewOrder : toList lexOrder = map catalogRoot (scanRootCatalog 0 newTrail)
  0 lexOldCoordinates : toList lexOld = map (\e => rootDistance ne ke oldTrail (catalogOrdinal e)) (scanRootCatalog 0 oldTrail)
  0 lexNewCoordinates : toList lexNew = map (\e => rootDistance ne ke newTrail (catalogOrdinal e)) (scanRootCatalog 0 newTrail)
  0 lexSelectedProgress : RootLexProgress lexOrder selected lexNew lexOld

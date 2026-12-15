module DGamma.L2R77BirthRankJoin

import Data.List
import DGamma.Calculus
import DGamma.CP5AvailabilityAwarePlacement
import DGamma.L2R5RootCatalog

%default total
%unbound_implicits off

||| The two selected rows have their own physical ordinals, the same
||| actual payload, and the same earlier catalog. Their shared rank is
||| length prior; equality of raw names alone does not establish this.
public export
record BirthRankJoin {name, key, world, error : Type} {value : key -> Type}
  {first, oldEnd, newEnd : SystemState name key value world error}
  {old : Transitions first oldEnd} {new : Transitions first newEnd}
  (left : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value old)
  (right : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value new)
  (prior : List (RootCatalogEntry name key world error value))
  (leftOrdinal, rightOrdinal : Nat) (root : name) (component : Component key value world error) where
  constructor MkBirthRankJoin
  0 afterLeft : List (RootCatalogEntry name key world error value)
  0 afterRight : List (RootCatalogEntry name key world error value)
  0 leftAtJoin : scanRootCatalog 0 left = prior ++ MkRootCatalogEntry leftOrdinal root component :: afterLeft
  0 rightAtJoin : scanRootCatalog 0 right = prior ++ MkRootCatalogEntry rightOrdinal root component :: afterRight

module DGamma.L2R59LeafLifeCatalog

import Data.List
import Decidable.Equality
import DGamma.Coeffects
import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5AvailabilityAwarePlacement
import DGamma.L2R5RootCatalog
import DGamma.L2R26WordBirth
import DGamma.L2R35LeafSuffix

%default total
%unbound_implicits off

||| Native Begin/Finish pairs add no root births to the availability
||| catalog at any offset. This is a catalog fact, not a phase fact.
export
0 checkedLeafLifeCatalogEmpty : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (offset : Nat) -> {0 roster : List name} ->
  {0 start, finish : SystemState name key value world error} ->
  (life : EmptyLeafLife ne ke roster start finish) ->
  scanRootCatalog offset (nativeTrailOfChain (leafLifeTrace ne ke life)) = []
checkedLeafLifeCatalogEmpty ne ke offset LeafLifeDone = Refl
checkedLeafLifeCatalogEmpty ne ke offset (LeafLifeThen actor began finished tail) =
  checkedLeafLifeCatalogEmpty ne ke (S (S offset)) tail

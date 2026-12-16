module DGamma.CP5L3R52MappedProviderReads

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.Metatheory
import Data.List.Elem
import Decidable.Equality

%default total
%unbound_implicits off

||| Successful provider snapshots and scans at a mapped dependency key.
||| The values have the same type, but there is no equality field for them.
public export
record L3R52MappedProviderReads
  {name, key, world, error : Type} {value : key -> Type}
  (nameEq : DecEq name) (keyEq : DecEq key) (raw : NameBijection name)
  (left, right : SystemState name key value world error)
  (wanted : key) (providerL, providerR : name) where
  constructor MkL3R52MappedProviderReads
  0 mappedProvider : renameForward raw providerL = providerR
  0 leftProviderScan : providerOf @{nameEq} @{keyEq} {value = value} {world = world} {error = error}
    wanted (registry left) = Just providerL
  0 rightProviderScan : providerOf @{nameEq} @{keyEq} {value = value} {world = world} {error = error}
    wanted (registry right) = Just providerR
  0 leftProviderValue : value wanted
  0 rightProviderValue : value wanted
  0 leftProviderSnapshot : StableProviderValue name key world error value nameEq keyEq providerL wanted leftProviderValue left
  0 rightProviderSnapshot : StableProviderValue name key world error value nameEq keyEq providerR wanted rightProviderValue right
  0 sameProviderComponent : fiberComponent (stableValueFiber leftProviderSnapshot) = fiberComponent (stableValueFiber rightProviderSnapshot)
  0 leftProviderDeclares : Elem wanted (dependencies (componentProvisions (fiberComponent (stableValueFiber leftProviderSnapshot))))
  0 rightProviderDeclares : Elem wanted (dependencies (componentProvisions (fiberComponent (stableValueFiber rightProviderSnapshot))))

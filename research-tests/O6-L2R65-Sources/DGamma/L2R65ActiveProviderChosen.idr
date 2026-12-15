module DGamma.L2R65ActiveProviderChosen

import Data.DPair
import Data.List
import Data.List.Elem
import Data.Maybe
import Decidable.Equality
import DGamma.Coeffects
import DGamma.Calculus
import DGamma.Metatheory
import DGamma.CP4DeletionSelectedForeignLifecycleAnchorOpen

%default total
%unbound_implicits off

||| An actual Active table read identifies the native resolver's choice on
||| this exact valid registry. Other cells' payloads remain abstract.
export
0 activeProviderChosen : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (actor : name) -> (k : key) ->
  (state : SystemState name key value world error) -> (row : Fiber name key value world error) -> (payload : value k) ->
  (0 valid : registryWellFormed {name} {key} {value} {world} {error} @{ne} @{ke} state = True) ->
  (0 found : lookupFiber {name} {key} {value} {world} {error} @{ne} actor (registry state) = Just row) ->
  (0 active : isActive (fiberLifecycle row) = True) ->
  (0 read : lookupBinding @{ke} k (ownedValues (fiberTable row)) = Just payload) ->
  providerOf {name} {key} {value} {world} {error} @{ne} @{ke} k (registry state) = Just actor
activeProviderChosen {name} {key} {value} {world} {error} ne ke actor k
  (MkSystemState ambient (MkCoeffectContext entries unique)) row payload valid found active read =
  case isJustTrueWitness (providerOf @{ne} @{ke} k (MkCoeffectContext entries unique))
    (exists (Bind actor row) entries ownerEntry (rewrite active in cong isJust read)) of
    (selected ** confirmed) => choose selected confirmed
  where
    Item : Type
    Item = Binding name (FiberAt name key value world error)

    0 ownerEntry : Elem (Bind actor row) entries
    ownerEntry = lookupEntryElemOpenAnchor ne actor entries row found

    Usable : Item -> Bool
    Usable (Bind n fiber) = isActive (fiberLifecycle fiber) && memberKey @{ke} k (ownedValues (fiberTable fiber))

    0 exists : (entry : Item) -> (items : List Item) -> (0 kept : Elem entry items) -> (0 live : Usable entry = True) ->
      isJust (providerIn {name} {key} {value} {world} {error} @{ne} @{ke} k items) = True
    exists _ (Bind n fiber :: rest) Here live = rewrite live in Refl
    exists entry (Bind other fiber :: rest) (There later) live =
      observe (isActive (fiberLifecycle fiber) && memberKey @{ke} k (ownedValues (fiberTable fiber))) Refl
      where
        0 observe : (seen : Bool) -> (0 tested :
          (isActive (fiberLifecycle fiber) && memberKey @{ke} k (ownedValues (fiberTable fiber))) = seen) ->
          isJust (providerIn {name} {key} {value} {world} {error} @{ne} @{ke} k (Bind other fiber :: rest)) = True
        observe False tested = rewrite tested in exists entry rest later live
        observe True tested = rewrite tested in Refl

    0 choose : (selected : name) ->
      (0 confirmed : providerOf {name} {key} {value} {world} {error} @{ne} @{ke} k (MkCoeffectContext entries unique) = Just selected) ->
      providerOf {name} {key} {value} {world} {error} @{ne} @{ke} k (MkCoeffectContext entries unique) = Just actor
    choose selected confirmed = case providerOfSound ne ke k selected (MkCoeffectContext entries unique) confirmed of
      MkProviderOfSound fiber lookupAt _ _ installed => trans confirmed (cong Just (sameOwner selected fiber lookupAt installed))
      where
        0 sameOwner : (selected : name) -> (fiber : Fiber name key value world error) ->
          (0 lookupAt : lookupFiber {name} {key} {value} {world} {error} @{ne} selected (MkCoeffectContext entries unique) = Just fiber) ->
          (0 installed : isJust (valueFromProvider {name} {key} {value} {world} {error} @{ne} @{ke} selected k (MkCoeffectContext entries unique)) = True) -> selected = actor
        sameOwner selected fiber lookupAt installed = pairwiseSharedProvisionSameName ke entries
          (registryWellFormedPairwiseOpenAnchor ne ke (MkSystemState ambient (MkCoeffectContext entries unique)) valid)
          selected actor fiber row (lookupEntryElemOpenAnchor ne selected entries fiber lookupAt) ownerEntry k
          (ownedSound (fiberTable fiber) k (memberKeyTrueElemOpenAnchor ke k (ownedValues (fiberTable fiber))
            (trans (sym (cong isJust valueRead)) installed)))
          (ownedSound (fiberTable row) k (memberKeyTrueElemOpenAnchor ke k (ownedValues (fiberTable row)) (cong isJust read)))
          where
            0 valueRead : valueFromProvider {name} {key} {value} {world} {error} @{ne} @{ke} selected k (MkCoeffectContext entries unique) =
              lookupBinding @{ke} k (ownedValues (fiberTable fiber))
            valueRead = rewrite lookupAt in Refl

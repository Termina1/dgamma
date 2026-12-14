module DGamma.R245OwnedDeclarationBefore

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP4DeletionSelectedOwn
import DGamma.CP4DeletionSelectedForeignLifecycleAnchorOpen
import Data.List.Elem
import Data.Maybe
import Decidable.Equality

%default total
%unbound_implicits off

||| If a pre-existing actor becomes the actual provider of a key after its
||| update, that key was already in its static declaration before the edge.
||| No equality of runtime tables is required; the rule may create a value.
public export
0 r245OwnedDeclarationBefore :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (actor : name) -> (wanted : key) ->
  (source, target : Registry name key value world error) ->
  RegistryLocalUpdate name key world error value nameEq actor source target ->
  (old : Fiber name key value world error) -> lookupFiber @{nameEq} actor source = Just old ->
  providerOf @{nameEq} @{keyEq} {value = value} {world = world} {error = error} wanted target = Just actor ->
  Elem wanted (dependencies (componentProvisions (fiberComponent old)))
r245OwnedDeclarationBefore nameEq keyEq actor wanted source _ (LocalInsert next absent) old found selected =
  void (nothingIsNotJust (trans (sym absent) found))
r245OwnedDeclarationBefore nameEq keyEq actor wanted source _ LocalDelete old found selected =
  void (nothingIsNotJust (trans (sym (lookupDeleteSelf @{nameEq} actor source))
    (providerOfLookup (providerOfSound nameEq keyEq wanted actor (deleteBinding @{nameEq} actor source) selected))))
r245OwnedDeclarationBefore {name} {key} {world} {error} {value} nameEq keyEq actor wanted source _
  (LocalReplace newer {oldFiber} {oldFound} {staticComponent}) old found selected =
  declare (providerOfSound nameEq keyEq wanted actor (replaceBinding @{nameEq} actor newer source) selected)
  where
    0 declare : ProviderOfSound name key world error value nameEq keyEq wanted actor (replaceBinding @{nameEq} actor newer source) ->
      Elem wanted (dependencies (componentProvisions (fiberComponent old)))
    declare (MkProviderOfSound fiber provided _ _ hasValue) =
      replace {p = \component => Elem wanted (dependencies (componentProvisions component))}
        (trans (cong fiberComponent (justInjective (trans (sym provided)
          (lookupReplacedFiber @{nameEq} actor oldFiber newer source oldFound))))
          (trans staticComponent (cong fiberComponent (justInjective (trans (sym oldFound) found)))))
        (ownedSound (fiberTable fiber) wanted (memberKeyTrueElemOpenAnchor keyEq wanted (ownedValues (fiberTable fiber))
          (replace {p = \available => isJust available = True}
            (the (valueFromProvider @{nameEq} @{keyEq} {value = value} {world = world} {error = error}
              actor wanted (replaceBinding @{nameEq} actor newer source) = lookupBinding @{keyEq} wanted (ownedValues (fiberTable fiber)))
              (rewrite provided in Refl)) hasValue)))

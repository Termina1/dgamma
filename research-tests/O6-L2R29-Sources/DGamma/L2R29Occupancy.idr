module DGamma.L2R29Occupancy

import Builtin
import Prelude.Basics
import Prelude.Types
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP4DeletionSelectedForeignLifecycleAnchorOpen
import DGamma.CP5AvailabilityAwarePlacement
import DGamma.L2R24Lifetime
import DGamma.L2R28BlockedInsert
import Data.List
import Data.List.Elem
import Data.Maybe
import Decidable.Equality

%default total
%unbound_implicits off

||| Interpret a registry lookup as membership in its real entry list.
export
0 lookupFiberInRegistryEntries : {name, key, world, error : Type} -> {value : key -> Type} ->
  (reader : DecEq name) -> (source : Registry name key value world error) ->
  (child : name) -> (fiber : Fiber name key value world error) ->
  (0 found : lookupFiber @{reader} child source = Just fiber) ->
  Elem (Bind child fiber) (registryFibers source)
lookupFiberInRegistryEntries reader (MkCoeffectContext entries _) child fiber found =
  lookupEntryElemOpenAnchor reader child entries fiber found

||| A declared overlap at the very same source, read at the specified
||| name dictionary and checked with the very same key dictionary as free.
||| No statement about applicability under every hypothetical writer.
export
0 liveDeclarationContradictsFree : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (source : SystemState name key value world error) ->
  (child : name) -> (parent : Parent name) -> (declared, wanted : Component key value world error) ->
  (0 present : declarationAt ne child source = Just (parent, declared)) ->
  (0 overlap : provisionOverlap @{ke} (componentProvisions wanted) (componentProvisions declared) = True) ->
  (0 free : DGamma.CP5AvailabilityAwarePlacement.rootDeclaredProvisionsFree name key world error value ke wanted source = True) -> Void
liveDeclarationContradictsFree {name} {key} {world} {error} {value} ne ke source child parent declared wanted present overlap free =
  observed (lookupFiber @{ne} child (registry source)) Refl
  where
    0 observed : (seen : Maybe (Fiber name key value world error)) ->
      (0 found : lookupFiber @{ne} child (registry source) = seen) -> Void
    observed Nothing found = absurd (trans (sym (cong declarationView found)) present)
    observed (Just fiber) found = absurd (trans (sym blocked) free)
      where
        0 componentExact : fiberComponent fiber = declared
        componentExact = cong snd (justInjective (trans (sym (cong declarationView found)) present))
        0 blocked : DGamma.CP5AvailabilityAwarePlacement.rootDeclaredProvisionsFree name key world error value ke wanted source = False
        blocked = memberBlocksProvisions ke (componentProvisions wanted) child fiber (registryFibers (registry source))
          (lookupFiberInRegistryEntries ne (registry source) child fiber found)
          (trans (cong (\c => provisionOverlap @{ke} (componentProvisions wanted) (componentProvisions c)) componentExact) overlap)

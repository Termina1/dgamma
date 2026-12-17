module DGamma.CP5O20WellFormedRebaseSpike

import DGamma.Core
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP3
import DGamma.CP5O20ControlRebaseSpike
import DGamma.CP5O20AllNameSynchronizationSpike
import Data.List
import Data.List.Elem
import Data.Maybe
import Decidable.Equality

%default total
%unbound_implicits off

0 parentsInvariantLookup :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (wanted : name) ->
  (fiber : Fiber name key value world error) ->
  (entries : List (Binding name (FiberAt name key value world error))) ->
  (fibers : Registry name key value world error) ->
  lookupEntries @{nameEq} {value = FiberAt name key value world error} wanted entries = Just fiber ->
  parentsInvariant @{nameEq} {key} {value} {world} {error} entries fibers = True ->
  parentInvariant @{nameEq} {key} {value} {world} {error} (fiberParent fiber) fibers = True
parentsInvariantLookup nameEq wanted fiber [] fibers found valid =
  void (nothingIsNotJust found)
parentsInvariantLookup nameEq wanted fiber (Bind actor row :: rest) fibers found valid
  with (decEq @{nameEq} wanted actor)
  parentsInvariantLookup nameEq actor fiber (Bind actor row :: rest) fibers found valid | (Yes Refl) =
    case justInjective found of Refl => cp3AndLeftTrue _ _ valid
  parentsInvariantLookup nameEq wanted fiber (Bind actor row :: rest) fibers found valid | (No _) =
    parentsInvariantLookup nameEq wanted fiber rest fibers found (cp3AndRightTrue _ _ valid)

0 observedJust : {a : Type} -> (observed : Maybe a) -> isJust observed = True ->
  (item : a ** observed = Just item)
observedJust Nothing eq = void (absurd eq)
observedJust (Just item) eq = (item ** Refl)

||| Definition 58 / Lemma 56: a parent referenced by an actual registry row
||| belongs to that same registry. In particular it need not be supported.
export
0 wellFormedParentPresent :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  (state : SystemState name key value world error) ->
  registryWellFormed @{nameEq} @{keyEq} state = True ->
  (actor : name) -> (fiber : Fiber name key value world error) ->
  lookupFiber @{nameEq} actor (registry state) = Just fiber ->
  (parent : name) -> fiberParent fiber = ChildOf parent ->
  (row : Fiber name key value world error ** lookupFiber @{nameEq} parent (registry state) = Just row)
wellFormedParentPresent nameEq keyEq (MkSystemState ambient (MkCoeffectContext entries unique))
  valid actor fiber found parent isChild =
    observedJust (lookupFiber @{nameEq} parent (MkCoeffectContext entries unique))
      (replace {p = \p => parentInvariant @{nameEq} p (MkCoeffectContext entries unique) = True}
        isChild (parentsInvariantLookup nameEq actor fiber entries (MkCoeffectContext entries unique) found
          (cp3AndLeftTrue _ _ valid)))

0 viewReferencePresent :
  {name, key, world, error : Type} -> {value : key -> Type} -> {deps : List key} ->
  (nameEq : DecEq name) -> (fibers : Registry name key value world error) ->
  (view : View name deps) ->
  viewProvidersInvariant @{nameEq} {key} {value} {world} {error} fibers view = True ->
  (provider : name) -> Elem provider (viewProviders view) ->
  (row : Fiber name key value world error ** lookupFiber @{nameEq} provider fibers = Just row)
viewReferencePresent nameEq fibers EmptyView valid provider member = absurd member
viewReferencePresent {name} {key} {value} {world} {error} nameEq fibers
  (ProviderView head tail) valid provider member
  with (lookupFiber @{nameEq} {key} {value} {world} {error} head fibers) proof exact
  viewReferencePresent nameEq fibers (ProviderView head tail) valid provider member | Nothing =
    void (absurd valid)
  viewReferencePresent nameEq fibers (ProviderView head tail) valid _ Here | Just row =
    (row ** exact)
  viewReferencePresent nameEq fibers (ProviderView head tail) valid provider (There inside) | Just row =
    viewReferencePresent nameEq fibers tail
      (cp3AndRightTrue (stableProvider (fiberLifecycle row))
        (viewProvidersInvariant @{nameEq} fibers tail) valid) provider inside

0 viewBindingReferencePresent :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (deps : List key) ->
  (fibers : Registry name key value world error) -> (view : View name deps) ->
  viewBindingsInvariant @{nameEq} @{keyEq} {value} {world} {error} deps view fibers = True ->
  (provider : name) -> Elem provider (viewProviders view) ->
  (row : Fiber name key value world error ** lookupFiber @{nameEq} provider fibers = Just row)
viewBindingReferencePresent nameEq keyEq deps fibers view valid provider member =
  viewReferencePresent nameEq fibers view (cp3AndLeftTrue _ _ valid) provider member

0 fiberViewReferencePresent :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  (fibers : Registry name key value world error) ->
  (fiber : Fiber name key value world error) ->
  fiberViewInvariant @{nameEq} @{keyEq} fiber fibers = True ->
  (provider : name) -> Elem provider (o20LifecycleControlNames (fiberLifecycle fiber)) ->
  (row : Fiber name key value world error ** lookupFiber @{nameEq} provider fibers = Just row)
fiberViewReferencePresent nameEq keyEq fibers (MkFiber component parent retired table (Inactive outcome)) valid provider member =
  absurd member
fiberViewReferencePresent nameEq keyEq fibers (MkFiber component parent retired table (Reloading rest accumulator view)) valid provider member =
  viewBindingReferencePresent nameEq keyEq _ fibers view valid provider member
fiberViewReferencePresent nameEq keyEq fibers (MkFiber component parent retired table (Active accumulator view)) valid provider member =
  viewBindingReferencePresent nameEq keyEq _ fibers view valid provider member
fiberViewReferencePresent nameEq keyEq fibers (MkFiber component parent retired table (Unloading accumulator view outcome)) valid provider member =
  viewBindingReferencePresent nameEq keyEq _ fibers view valid provider member

||| Definition 58 / Lemma 56: every referenced committed provider, not only
||| a currently supported one, is covered by the same registry's live domain.
export
0 wellFormedViewProviderPresent :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  (state : SystemState name key value world error) ->
  registryWellFormed @{nameEq} @{keyEq} state = True ->
  (actor : name) -> (fiber : Fiber name key value world error) ->
  lookupFiber @{nameEq} actor (registry state) = Just fiber ->
  (provider : name) -> Elem provider (o20LifecycleControlNames (fiberLifecycle fiber)) ->
  (row : Fiber name key value world error ** lookupFiber @{nameEq} provider (registry state) = Just row)
wellFormedViewProviderPresent nameEq keyEq (MkSystemState ambient (MkCoeffectContext entries unique))
  valid actor fiber found provider member =
    fiberViewReferencePresent nameEq keyEq (MkCoeffectContext entries unique) fiber
      (viewsInvariantLookup nameEq keyEq actor fiber entries (MkCoeffectContext entries unique) found
        (wellFormedViewsInvariant nameEq keyEq ambient (MkCoeffectContext entries unique) valid)) provider member

||| Rebase the full runtime relation by agreement on just the live source
||| domain. The parent and provider agreements follow from Definition 58;
||| names absent on the left need no agreement by bijectivity.
export
0 o20RebaseWellFormedCut :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (before, after : NameBijection name) ->
  (left, right : SystemState name key value world error) ->
  registryWellFormed @{nameEq} @{keyEq} left = True ->
  O20AllNameCut name key world error value nameEq before left right ->
  (0 agreeCurrent : (point : name) -> (fiber : Fiber name key value world error) ->
    lookupFiber @{nameEq} point (registry left) = Just fiber ->
    renameForward before point = renameForward after point) ->
  O20AllNameCut name key world error value nameEq after left right
o20RebaseWellFormedCut nameEq keyEq before after left right valid old agreeCurrent =
  o20RebaseAllNameCutConditional nameEq before after left right old agreeCurrent
    (\actor, fiber, found, parent, isParent =>
      case wellFormedParentPresent nameEq keyEq left valid actor fiber found parent isParent of
        (row ** exact) => agreeCurrent parent row exact)
    (\actor, fiber, found, provider, member =>
      case wellFormedViewProviderPresent nameEq keyEq left valid actor fiber found provider member of
        (row ** exact) => agreeCurrent provider row exact)

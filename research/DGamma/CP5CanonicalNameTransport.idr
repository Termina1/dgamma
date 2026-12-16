module DGamma.CP5CanonicalNameTransport

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import Data.List
import Data.List.Elem
import Data.Maybe
import Decidable.Equality

%default total

export
0 nameImageInjective : (move : NameBijection name) ->
  {a, b : name} -> renameForward move a = renameForward move b -> a = b
nameImageInjective move {a} {b} same = trans (sym (renameLeftInverse move a))
  (trans (cong (renameBackward move) same) (renameLeftInverse move b))

public export
transportParent : NameBijection name -> Parent name -> Parent name
transportParent move Root = Root
transportParent move (ChildOf p) = ChildOf (renameForward move p)

public export
transportView : NameBijection name -> View name deps -> View name deps
transportView move EmptyView = EmptyView
transportView move (ProviderView p tail) = ProviderView (renameForward move p) (transportView move tail)

public export
transportLife : NameBijection name -> Lifecycle key value world error name deps provision ->
  Lifecycle key value world error name deps provision
transportLife move (Inactive outcome) = Inactive outcome
transportLife move (Reloading rest undo view) = Reloading rest undo (transportView move view)
transportLife move (Active undo view) = Active undo (transportView move view)
transportLife move (Unloading undo view outcome) = Unloading undo (transportView move view) outcome

public export
transportFiber : NameBijection name -> Fiber name key value world error -> Fiber name key value world error
transportFiber move (MkFiber component parent bit table life) =
  MkFiber component (transportParent move parent) bit table (transportLife move life)

public export
transportEntry : {name, key, world, error : Type} -> {value : key -> Type} ->
  NameBijection name -> Binding name (FiberAt name key value world error) -> Binding name (FiberAt name key value world error)
transportEntry move (Bind owner fiber) = Bind (renameForward move owner) (transportFiber move fiber)

private
0 imageMember : {name, key, world, error : Type} -> {value : key -> Type} ->
  (move : NameBijection name) -> (owner : name) ->
  (entries : List (Binding name (FiberAt name key value world error))) ->
  Elem (renameForward move owner) (bindingKeys (map (transportEntry {name} {key} {world} {error} {value} move) entries)) -> Elem owner (bindingKeys entries)
imageMember move owner [] member impossible
imageMember {name} {key} {world} {error} {value} move owner (Bind current fiber :: rest) member = descend _ member Refl
  where
    0 descend : (observed : name) ->
      Elem observed (renameForward move current :: bindingKeys (map (transportEntry {name} {key} {world} {error} {value} move) rest)) ->
      renameForward move owner = observed -> Elem owner (current :: bindingKeys rest)
    descend _ Here same = replace {p = \n => Elem n (current :: bindingKeys rest)} (sym (nameImageInjective move same)) Here
    descend _ (There later) Refl = There (imageMember move owner rest later)

private
0 imageUnique : {name, key, world, error : Type} -> {value : key -> Type} ->
  (move : NameBijection name) -> (entries : List (Binding name (FiberAt name key value world error))) ->
  UniqueKeys (bindingKeys entries) -> UniqueKeys (bindingKeys (map (transportEntry {name} {key} {world} {error} {value} move) entries))
imageUnique move [] UniqueNil = UniqueNil
imageUnique move (Bind owner fiber :: rest) (UniqueCons missing distinct) =
  UniqueCons (missing . imageMember move owner rest) (imageUnique move rest distinct)

public export
transportRegistry : {name, key, world, error : Type} -> {value : key -> Type} ->
  NameBijection name -> Registry name key value world error -> Registry name key value world error
transportRegistry {name} {key} {world} {error} {value} move (MkCoeffectContext entries distinct) = MkCoeffectContext
  (map (transportEntry {name} {key} {world} {error} {value} move) entries) (imageUnique move entries distinct)

public export
transportState : {name, key, world, error : Type} -> {value : key -> Type} ->
  NameBijection name -> SystemState name key value world error -> SystemState name key value world error
transportState move (MkSystemState ambient entries) = MkSystemState ambient (transportRegistry move entries)

export
0 imageLookupEntries : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (move : NameBijection name) -> (owner : name) ->
  (entries : List (Binding name (FiberAt name key value world error))) ->
  lookupEntries @{ne} (renameForward move owner) (map (transportEntry {name} {key} {world} {error} {value} move) entries) =
  map (transportFiber move) (lookupEntries @{ne} owner entries)
imageLookupEntries ne move owner [] = Refl
imageLookupEntries ne move owner (Bind current fiber :: rest) with (decEq @{ne} owner current)
  imageLookupEntries ne move owner (Bind owner fiber :: rest) | Yes Refl with (decEq @{ne} (renameForward move owner) (renameForward move owner))
    imageLookupEntries ne move owner (Bind owner fiber :: rest) | Yes Refl | Yes Refl = Refl
    imageLookupEntries ne move owner (Bind owner fiber :: rest) | Yes Refl | No different = void (different Refl)
  imageLookupEntries ne move owner (Bind current fiber :: rest) | No different with (decEq @{ne} (renameForward move owner) (renameForward move current))
    imageLookupEntries ne move owner (Bind current fiber :: rest) | No different | Yes same = void (different (nameImageInjective move same))
    imageLookupEntries ne move owner (Bind current fiber :: rest) | No different | No _ = imageLookupEntries ne move owner rest

export
0 imageLookup : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (move : NameBijection name) -> (owner : name) ->
  (fibers : Registry name key value world error) ->
  lookupFiber {key} {value} {world} {error} @{ne} (renameForward move owner) (transportRegistry {name} {key} {world} {error} {value} move fibers) =
  map (transportFiber move) (lookupFiber {key} {value} {world} {error} @{ne} owner fibers)
imageLookup {name} {key} {world} {error} {value} ne move owner (MkCoeffectContext entries _) = imageLookupEntries {name} {key} {world} {error} {value} ne move owner entries

private
0 imageReplaceEntries : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (move : NameBijection name) -> (owner : name) -> (next : Fiber name key value world error) ->
  (entries : List (Binding name (FiberAt name key value world error))) ->
  replaceEntries @{ne} (renameForward move owner) (transportFiber move next) (map (transportEntry {name} {key} {world} {error} {value} move) entries) =
  map (transportEntry {name} {key} {world} {error} {value} move) (replaceEntries @{ne} owner next entries)
imageReplaceEntries ne move owner next [] = Refl
imageReplaceEntries ne move owner next (Bind current fiber :: rest) with (decEq @{ne} owner current)
  imageReplaceEntries ne move owner next (Bind owner fiber :: rest) | Yes Refl with (decEq @{ne} (renameForward move owner) (renameForward move owner))
    imageReplaceEntries ne move owner next (Bind owner fiber :: rest) | Yes Refl | Yes Refl = Refl
    imageReplaceEntries ne move owner next (Bind owner fiber :: rest) | Yes Refl | No different = void (different Refl)
  imageReplaceEntries ne move owner next (Bind current fiber :: rest) | No different with (decEq @{ne} (renameForward move owner) (renameForward move current))
    imageReplaceEntries ne move owner next (Bind current fiber :: rest) | No different | Yes same = void (different (nameImageInjective move same))
    imageReplaceEntries ne move owner next (Bind current fiber :: rest) | No different | No _ =
      cong (transportEntry move (Bind current fiber) ::) (imageReplaceEntries ne move owner next rest)

export
0 imageReplace : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (move : NameBijection name) -> (owner : name) -> (next : Fiber name key value world error) ->
  (left, right : Registry name key value world error) ->
  bindings right = map (transportEntry {name} {key} {world} {error} {value} move) (bindings left) ->
  bindings (replaceBinding @{ne} (renameForward move owner) (transportFiber move next) right) =
  map (transportEntry {name} {key} {world} {error} {value} move) (bindings (replaceBinding @{ne} owner next left))
imageReplace {name} {key} {world} {error} {value} ne move owner next (MkCoeffectContext entries _) (MkCoeffectContext other _) same =
  trans (cong (replaceEntries @{ne} (renameForward move owner) (transportFiber move next)) same)
    (imageReplaceEntries {name} {key} {world} {error} {value} ne move owner next entries)

private
0 imageDeleteEntries : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (move : NameBijection name) -> (owner : name) ->
  (entries : List (Binding name (FiberAt name key value world error))) ->
  deleteEntries @{ne} (renameForward move owner) (map (transportEntry {name} {key} {world} {error} {value} move) entries) =
  map (transportEntry {name} {key} {world} {error} {value} move) (deleteEntries @{ne} owner entries)
imageDeleteEntries ne move owner [] = Refl
imageDeleteEntries ne move owner (Bind current fiber :: rest) with (decEq @{ne} owner current)
  imageDeleteEntries ne move owner (Bind owner fiber :: rest) | Yes Refl with (decEq @{ne} (renameForward move owner) (renameForward move owner))
    imageDeleteEntries ne move owner (Bind owner fiber :: rest) | Yes Refl | Yes Refl = Refl
    imageDeleteEntries ne move owner (Bind owner fiber :: rest) | Yes Refl | No different = void (different Refl)
  imageDeleteEntries ne move owner (Bind current fiber :: rest) | No different with (decEq @{ne} (renameForward move owner) (renameForward move current))
    imageDeleteEntries ne move owner (Bind current fiber :: rest) | No different | Yes same = void (different (nameImageInjective move same))
    imageDeleteEntries ne move owner (Bind current fiber :: rest) | No different | No _ =
      cong (transportEntry move (Bind current fiber) ::) (imageDeleteEntries ne move owner rest)

export
0 imageDelete : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (move : NameBijection name) -> (owner : name) ->
  (left, right : Registry name key value world error) ->
  bindings right = map (transportEntry {name} {key} {world} {error} {value} move) (bindings left) ->
  bindings (deleteBinding @{ne} (renameForward move owner) right) =
  map (transportEntry {name} {key} {world} {error} {value} move) (bindings (deleteBinding @{ne} owner left))
imageDelete {name} {key} {world} {error} {value} ne move owner (MkCoeffectContext entries _) (MkCoeffectContext other _) same =
  trans (cong (deleteEntries @{ne} (renameForward move owner)) same)
    (imageDeleteEntries {name} {key} {world} {error} {value} ne move owner entries)

||| Equality of ordered rows, not of the unrelated erased uniqueness witnesses.
public export
0 RegistryImage : {name, key, world, error : Type} -> {value : key -> Type} ->
  NameBijection name -> Registry name key value world error -> Registry name key value world error -> Type
RegistryImage {name} {key} {world} {error} {value} move left right =
  bindings right = map (transportEntry {name} {key} {world} {error} {value} move) (bindings left)

public export
0 StateImage : {name, key, world, error : Type} -> {value : key -> Type} ->
  NameBijection name -> SystemState name key value world error -> SystemState name key value world error -> Type
StateImage move left right = (worldState right = worldState left, RegistryImage move (registry left) (registry right))

export
0 lookupImage : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (move : NameBijection name) -> (owner : name) ->
  (left, right : Registry name key value world error) -> RegistryImage {name} {key} {world} {error} {value} move left right ->
  lookupFiber {key} {value} {world} {error} @{ne} (renameForward move owner) right =
  map (transportFiber move) (lookupFiber {key} {value} {world} {error} @{ne} owner left)
lookupImage {name} {key} {world} {error} {value} ne move owner (MkCoeffectContext entries _) (MkCoeffectContext other _) exact =
  trans (cong (lookupEntries @{ne} (renameForward move owner)) exact)
    (imageLookupEntries {name} {key} {world} {error} {value} ne move owner entries)

export
0 mappedLength : {a, b : Type} -> (f : a -> b) -> (xs : List a) -> length (map f xs) = length xs
mappedLength f [] = Refl
mappedLength f (_ :: rest) = cong S (mappedLength f rest)

export
0 isJustImage : {a, b : Type} -> (f : a -> b) -> (seen : Maybe a) -> isJust (map f seen) = isJust seen
isJustImage f Nothing = Refl
isJustImage f (Just _) = Refl

export
0 parentPresentImage : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (move : NameBijection name) -> (parent : Parent name) ->
  (left, right : Registry name key value world error) -> RegistryImage {name} {key} {world} {error} {value} move left right ->
  parentPresent {key} {value} {world} {error} @{ne} (transportParent move parent) right =
  parentPresent {key} {value} {world} {error} @{ne} parent left
parentPresentImage ne move Root left right image = Refl
parentPresentImage {key} {value} {world} {error} ne move (ChildOf p) left right image = trans
  (cong isJust (lookupImage ne move p left right image))
  (isJustImage (transportFiber move) (lookupFiber {key} {value} {world} {error} @{ne} p left))

export
0 activeImage : (move : NameBijection name) -> (life : Lifecycle key value world error name deps provision) ->
  isActive (transportLife move life) = isActive life
activeImage move (Inactive _) = Refl
activeImage move (Reloading _ _ _) = Refl
activeImage move (Active _ _) = Refl
activeImage move (Unloading _ _ _) = Refl

export
0 inactiveImage : (move : NameBijection name) -> (life : Lifecycle key value world error name deps provision) ->
  isInactive (transportLife move life) = isInactive life
inactiveImage move (Inactive _) = Refl
inactiveImage move (Reloading _ _ _) = Refl
inactiveImage move (Active _ _) = Refl
inactiveImage move (Unloading _ _ _) = Refl

export
0 stableImage : (move : NameBijection name) -> (life : Lifecycle key value world error name deps provision) ->
  stableProvider (transportLife move life) = stableProvider life
stableImage move (Inactive _) = Refl
stableImage move (Reloading _ _ _) = Refl
stableImage move (Active _ _) = Refl
stableImage move (Unloading _ _ _) = Refl

private
0 providerEntriesImage : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (move : NameBijection name) -> (k : key) ->
  (entries : List (Binding name (FiberAt name key value world error))) ->
  providerIn {value} {world} {error} @{ne} @{ke} k (map (transportEntry {name} {key} {world} {error} {value} move) entries) =
  map (renameForward move) (providerIn {value} {world} {error} @{ne} @{ke} k entries)
providerEntriesImage ne ke move k [] = Refl
providerEntriesImage ne ke move k (Bind n (MkFiber component parent bit table (Inactive outcome)) :: rest) =
  providerEntriesImage ne ke move k rest
providerEntriesImage ne ke move k (Bind n (MkFiber component parent bit table (Reloading restProgram undo view)) :: rest) =
  providerEntriesImage ne ke move k rest
providerEntriesImage ne ke move k (Bind n (MkFiber component parent bit table (Unloading undo view outcome)) :: rest) =
  providerEntriesImage ne ke move k rest
providerEntriesImage {name} {key} {world} {error} {value} ne ke move k (Bind n (MkFiber component parent bit table (Active undo view)) :: rest)
    with (lookupBinding @{ke} k (ownedValues table))
  providerEntriesImage ne ke move k (Bind n (MkFiber component parent bit table (Active undo view)) :: rest) | Nothing =
    providerEntriesImage ne ke move k rest
  providerEntriesImage ne ke move k (Bind n (MkFiber component parent bit table (Active undo view)) :: rest) | Just _ = Refl

private
0 providerImage : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (move : NameBijection name) -> (k : key) ->
  (left, right : Registry name key value world error) -> RegistryImage {name} {key} {world} {error} {value} move left right ->
  providerOf {value} {world} {error} @{ne} @{ke} k right = map (renameForward move) (providerOf {value} {world} {error} @{ne} @{ke} k left)
providerImage {name} {key} {world} {error} {value} ne ke move k (MkCoeffectContext entries _) (MkCoeffectContext other _) exact =
  trans (cong (providerIn {value} {world} {error} @{ne} @{ke} k) exact) (providerEntriesImage ne ke move k entries)

export
0 resolveViewImage : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (move : NameBijection name) -> (deps : List key) ->
  (left, right : Registry name key value world error) -> RegistryImage {name} {key} {world} {error} {value} move left right ->
  resolveView {value} {world} {error} @{ne} @{ke} deps right = map (transportView move) (resolveView {value} {world} {error} @{ne} @{ke} deps left)
resolveViewImage ne ke move [] left right image = Refl
resolveViewImage {name} {key} {value} {world} {error} ne ke move (k :: ks) left right image =
  inspect (providerOf {value} {world} {error} @{ne} @{ke} k left) Refl
  where
    0 inspect : (seen : Maybe name) -> providerOf {value} {world} {error} @{ne} @{ke} k left = seen ->
      resolveView {value} {world} {error} @{ne} @{ke} (k :: ks) right =
      map (transportView move) (resolveView {value} {world} {error} @{ne} @{ke} (k :: ks) left)
    inspect Nothing found = rewrite providerImage {name} {key} {world} {error} {value} ne ke move k left right image in
      rewrite found in Refl
    inspect (Just provider) found = rewrite providerImage {name} {key} {world} {error} {value} ne ke move k left right image in
      rewrite found in rewrite resolveViewImage {name} {key} {world} {error} {value} ne ke move ks left right image in
      commute (resolveView {value} {world} {error} @{ne} @{ke} ks left)
      where
        0 commute : (v : Maybe (View name ks)) ->
          map (ProviderView (renameForward move provider)) (map (transportView move) v) =
          map (transportView move) (map (ProviderView {k} provider) v)
        commute Nothing = Refl
        commute (Just _) = Refl

export
0 targetImage : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (move : NameBijection name) ->
  (component : Component key value world error) -> (parent : Parent name) -> (bit : Bool) ->
  (table : OwnedTable key value (componentProvisions component)) ->
  (life : Lifecycle key value world error name (dependencies (componentDependencies component)) (componentProvisions component)) ->
  (left, right : Registry name key value world error) -> RegistryImage {name} {key} {world} {error} {value} move left right ->
  targetFiber @{ne} @{ke} (transportFiber move (MkFiber component parent bit table life)) right =
  map (transportView move) (targetFiber @{ne} @{ke} (MkFiber component parent bit table life) left)
targetImage ne ke move component parent False table life left right image =
  resolveViewImage ne ke move (dependencies (componentDependencies component)) left right image
targetImage ne ke move component parent True table life left right image = Refl

export
0 valueLookupImage : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (move : NameBijection name) -> (owner : name) -> (k : key) ->
  (left, right : Registry name key value world error) -> RegistryImage {name} {key} {world} {error} {value} move left right ->
  valueFromProvider {world} {error} {value} @{ne} @{ke} (renameForward move owner) k right =
  valueFromProvider {world} {error} {value} @{ne} @{ke} owner k left
valueLookupImage {name} {key} {world} {error} {value} ne ke move owner k left right image =
  inspect (lookupFiber {key} {value} {world} {error} @{ne} owner left) Refl
  where
    0 inspect : (seen : Maybe (Fiber name key value world error)) -> lookupFiber {key} {value} {world} {error} @{ne} owner left = seen ->
      valueFromProvider {world} {error} {value} @{ne} @{ke} (renameForward move owner) k right =
      valueFromProvider {world} {error} {value} @{ne} @{ke} owner k left
    inspect Nothing found = rewrite lookupImage {name} {key} {value} {world} {error} ne move owner left right image in rewrite found in Refl
    inspect (Just (MkFiber _ _ _ _ _)) found =
      rewrite lookupImage {name} {key} {value} {world} {error} ne move owner left right image in rewrite found in Refl

export
0 committedValuesImage : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (move : NameBijection name) -> (deps : List key) -> (view : View name deps) ->
  (left, right : Registry name key value world error) -> RegistryImage {name} {key} {world} {error} {value} move left right ->
  resolveCommittedValues {value} {world} {error} @{ne} @{ke} deps (transportView move view) right =
  resolveCommittedValues {value} {world} {error} @{ne} @{ke} deps view left
committedValuesImage ne ke move [] EmptyView left right image = Refl
committedValuesImage {name} {key} {value} {world} {error} ne ke move (k :: ks) (ProviderView p laterView) left right image =
  inspect (valueFromProvider {value} {world} {error} @{ne} @{ke} p k left) Refl
  where
    0 inspect : (seen : Maybe (value k)) -> valueFromProvider {value} {world} {error} @{ne} @{ke} p k left = seen ->
      resolveCommittedValues {value} {world} {error} @{ne} @{ke} (k :: ks) (transportView move (ProviderView p laterView)) right =
      resolveCommittedValues {value} {world} {error} @{ne} @{ke} (k :: ks) (ProviderView p laterView) left
    inspect Nothing found = rewrite valueLookupImage {name} {key} {value} {world} {error} ne ke move p k left right image in
      rewrite found in Refl
    inspect (Just v) found = rewrite valueLookupImage {name} {key} {value} {world} {error} ne ke move p k left right image in
      rewrite found in cong (map (OneDepValue v)) (committedValuesImage {name} {key} {value} {world} {error} ne ke move ks laterView left right image)

export
0 viewEqImage : {name, key : Type} -> {deps : List key} ->
  (ne : DecEq name) -> (move : NameBijection name) -> (left, right : View name deps) ->
  viewEq @{ne} (transportView move left) (transportView move right) = viewEq @{ne} left right
viewEqImage ne move EmptyView EmptyView = Refl
viewEqImage ne move (ProviderView p ps) (ProviderView q qs) with (decEq @{ne} p q)
  viewEqImage ne move (ProviderView p ps) (ProviderView p qs) | Yes Refl with (decEq @{ne} (renameForward move p) (renameForward move p))
    viewEqImage ne move (ProviderView p ps) (ProviderView p qs) | Yes Refl | Yes Refl = viewEqImage ne move ps qs
    viewEqImage ne move (ProviderView p ps) (ProviderView p qs) | Yes Refl | No reject = void (reject Refl)
  viewEqImage ne move (ProviderView p ps) (ProviderView q qs) | No reject with (decEq @{ne} (renameForward move p) (renameForward move q))
    viewEqImage ne move (ProviderView p ps) (ProviderView q qs) | No reject | Yes same = void (reject (nameImageInjective move same))
    viewEqImage ne move (ProviderView p ps) (ProviderView q qs) | No reject | No _ = Refl

export
0 targetMatchesImage : {name, key : Type} -> {deps : List key} ->
  (ne : DecEq name) -> (move : NameBijection name) -> (view : View name deps) -> (target : Maybe (View name deps)) ->
  targetMatches @{ne} (map (transportView move) target) (transportView move view) = targetMatches @{ne} target view
targetMatchesImage ne move view Nothing = Refl
targetMatchesImage ne move view (Just target) = viewEqImage ne move target view

private
0 childEntryImage : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (move : NameBijection name) -> (parent : name) -> (entry : Binding name (FiberAt name key value world error)) ->
  isChildOf {key} {value} {world} {error} @{ne} (renameForward move parent) (transportEntry {name} {key} {world} {error} {value} move entry) =
  isChildOf {key} {value} {world} {error} @{ne} parent entry
childEntryImage ne move parent (Bind n (MkFiber component Root bit table life)) = Refl
childEntryImage ne move p (Bind n (MkFiber component (ChildOf q) bit table life)) with (decEq @{ne} p q)
  childEntryImage ne move p (Bind n (MkFiber component (ChildOf p) bit table life)) | Yes Refl with (decEq @{ne} (renameForward move p) (renameForward move p))
    childEntryImage ne move p (Bind n (MkFiber component (ChildOf p) bit table life)) | Yes Refl | Yes Refl = Refl
    childEntryImage ne move p (Bind n (MkFiber component (ChildOf p) bit table life)) | Yes Refl | No reject = void (reject Refl)
  childEntryImage ne move p (Bind n (MkFiber component (ChildOf q) bit table life)) | No reject with (decEq @{ne} (renameForward move p) (renameForward move q))
    childEntryImage ne move p (Bind n (MkFiber component (ChildOf q) bit table life)) | No reject | Yes same = void (reject (nameImageInjective move same))
    childEntryImage ne move p (Bind n (MkFiber component (ChildOf q) bit table life)) | No reject | No _ = Refl

private
0 childEntriesImage : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (move : NameBijection name) -> (parent : name) -> (entries : List (Binding name (FiberAt name key value world error))) ->
  hasChildIn {key} {value} {world} {error} @{ne} (renameForward move parent) (map (transportEntry {name} {key} {world} {error} {value} move) entries) =
  hasChildIn {key} {value} {world} {error} @{ne} parent entries
childEntriesImage ne move parent [] = Refl
childEntriesImage {name} {key} {world} {error} {value} ne move parent (entry :: rest) =
  cong2 (\a, b => a || b) (childEntryImage {name} {key} {world} {error} {value} ne move parent entry)
    (childEntriesImage {name} {key} {world} {error} {value} ne move parent rest)

export
0 hasChildImage : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (move : NameBijection name) -> (parent : name) ->
  (left, right : Registry name key value world error) -> RegistryImage {name} {key} {world} {error} {value} move left right ->
  hasChild {key} {value} {world} {error} @{ne} (renameForward move parent) right = hasChild {key} {value} {world} {error} @{ne} parent left
hasChildImage {name} {key} {world} {error} {value} ne move parent left right image =
  trans (cong (hasChildIn {key} {value} {world} {error} @{ne} (renameForward move parent)) image)
    (childEntriesImage {name} {key} {world} {error} {value} ne move parent (bindings left))

export
0 providesDisjointImage : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ke : DecEq key) -> (move : NameBijection name) -> (provision : CoeffectSpec key) ->
  (entries : List (Binding name (FiberAt name key value world error))) ->
  provisionsDisjointFrom {value} {world} {error} @{ke} provision (map (transportEntry {name} {key} {world} {error} {value} move) entries) =
  provisionsDisjointFrom {value} {world} {error} @{ke} provision entries
providesDisjointImage ke move provision [] = Refl
providesDisjointImage {name} {key} {world} {error} {value} ke move provision (Bind n (MkFiber component parent bit table life) :: rest) =
  cong (\b => not (provisionOverlap @{ke} provision (componentProvisions component)) && b)
    (providesDisjointImage {name} {key} {world} {error} {value} ke move provision rest)

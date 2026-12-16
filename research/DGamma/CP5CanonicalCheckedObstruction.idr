module DGamma.CP5CanonicalCheckedObstruction

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP5CanonicalReleaseOrder
import DGamma.CP5CanonicalScopeOrder

import DGamma.Metatheory
import Data.List
import Data.List.Elem
import Data.Maybe

import Decidable.Equality

%default total
%unbound_implicits off

private
0 reflectMember : {k : Type} -> (eq : DecEq k) -> (key : k) -> (keys : List k) -> elemDec @{eq} key keys = True -> Elem key keys
reflectMember eq key [] Refl impossible
reflectMember eq key (other :: rest) flag with (decEq @{eq} key other)
  reflectMember eq key (key :: rest) flag | Yes Refl = Here
  reflectMember eq key (other :: rest) flag | No _ = There (reflectMember eq key rest flag)

private
0 declaredOverlap : {key : Type} -> (ke : DecEq key) -> (wanted, held : List key) ->
  any (\k => elemDec @{ke} k held) wanted = True -> (shared : key ** (Elem shared wanted, Elem shared held))
declaredOverlap ke [] _ Refl impossible
declaredOverlap ke (head :: tail) held overlaps with (elemDec @{ke} head held) proof found
  declaredOverlap ke (head :: tail) held overlaps | True = (head ** (Here, reflectMember ke head held found))
  declaredOverlap ke (head :: tail) held overlaps | False = case declaredOverlap ke tail held overlaps of
    (shared ** (wants, holds)) => (shared ** (There wants, holds))

private
0 conflictingRow : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ke : DecEq key) -> (wanted : CoeffectSpec key) -> (rows : List (Binding name (FiberAt name key value world error))) ->
  provisionsDisjointFrom {value} {world} {error} @{ke} wanted rows = False ->
  (owner : name ** fiber : Fiber name key value world error ** shared : key **
    (Elem (Bind owner fiber) rows, Elem shared (dependencies wanted), Elem shared (dependencies (componentProvisions (fiberComponent fiber)))))
conflictingRow ke wanted [] Refl impossible
conflictingRow ke wanted (Bind owner fiber :: rest) blocked with (provisionOverlap @{ke} wanted (componentProvisions (fiberComponent fiber))) proof seen
  conflictingRow ke wanted (Bind owner fiber :: rest) blocked | True =
    case declaredOverlap ke (dependencies wanted) (dependencies (componentProvisions (fiberComponent fiber))) seen of
      (shared ** (requested, declared)) => (owner ** fiber ** shared ** (Here, requested, declared))
  conflictingRow ke wanted (Bind owner fiber :: rest) blocked | False = case conflictingRow ke wanted rest blocked of
    (other ** peer ** shared ** (member, requested, declared)) => (other ** peer ** shared ** (There member, requested, declared))

private
0 entryKey : {key : Type} -> {v : key -> Type} -> {actor : key} -> {valueAt : v actor} -> {rows : List (Binding key v)} ->
  Elem (Bind actor valueAt) rows -> Elem actor (bindingKeys rows)
entryKey Here = Here
entryKey (There later) = There (entryKey later)

private
0 lookupFromRow : {key : Type} -> {v : key -> Type} -> (eq : DecEq key) -> (actor : key) -> (valueAt : v actor) ->
  (rows : List (Binding key v)) -> UniqueKeys (bindingKeys rows) -> Elem (Bind actor valueAt) rows ->
  lookupEntries @{eq} actor rows = Just valueAt
lookupFromRow eq actor valueAt (Bind actor valueAt :: rest) _ Here with (decEq @{eq} actor actor)
  lookupFromRow eq actor valueAt (Bind actor valueAt :: rest) _ Here | Yes Refl = Refl
  lookupFromRow eq actor valueAt (Bind actor valueAt :: rest) _ Here | No reject = void (reject Refl)
lookupFromRow eq actor valueAt (Bind head current :: rest) (UniqueCons fresh unique) (There later) with (decEq @{eq} actor head)
  lookupFromRow eq actor valueAt (Bind actor current :: rest) (UniqueCons fresh unique) (There later) | Yes Refl = void (fresh (entryKey later))
  lookupFromRow eq actor valueAt (Bind head current :: rest) (UniqueCons fresh unique) (There later) | No _ = lookupFromRow eq actor valueAt rest unique later

private
0 lookupFromRegistry : {name, key, world, error : Type} -> {value : key -> Type} -> (ne : DecEq name) ->
  (owner : name) -> (fiber : Fiber name key value world error) -> (source : Registry name key value world error) ->
  Elem (Bind owner fiber) (registryFibers {name} {key} {value} {world} {error} source) -> lookupFiber @{ne} owner source = Just fiber
lookupFromRegistry ne owner fiber (MkCoeffectContext entries unique) member = lookupFromRow ne owner fiber entries unique member

||| Native O-Insert guard obstructions at an actual reached state. A key
||| obstruction carries the live declaring fiber even if its table is empty.
public export
data InsertionObstruction : {name, key, world, error : Type} -> {value : key -> Type} -> (ne : DecEq name) ->
  (actor : name) -> (parent : Parent name) -> (component : Component key value world error) -> SystemState name key value world error -> Type where
  OutsideParentScope : {name, key, world, error : Type} -> {value : key -> Type} -> {ne : DecEq name} ->
    {actor : name} -> {parent : Parent name} -> {component : Component key value world error} -> {source : SystemState name key value world error} ->
    (0 absent : parentPresent {name} {key} {value} {world} {error} @{ne} parent (registry source) = False) -> InsertionObstruction ne actor parent component source
  BeforeKeyRelease : {name, key, world, error : Type} -> {value : key -> Type} -> {ne : DecEq name} ->
    {actor : name} -> {parent : Parent name} -> {component : Component key value world error} -> {source : SystemState name key value world error} ->
    (incumbent : name) -> (shared : key) -> Elem shared (dependencies (componentProvisions component)) ->
    LiveDeclaration ne incumbent shared source -> InsertionObstruction ne actor parent component source
  RawNameStillPresent : {name, key, world, error : Type} -> {value : key -> Type} -> {ne : DecEq name} ->
    {actor : name} -> {parent : Parent name} -> {component : Component key value world error} -> {source : SystemState name key value world error} ->
    (fiber : Fiber name key value world error) -> (0 found : lookupFiber @{ne} actor (registry source) = Just fiber) ->
    InsertionObstruction ne actor parent component source

private
0 freshApplication : {key : Type} -> {v : key -> Type} -> (eq : DecEq key) -> (actor : key) -> (item : v actor) ->
  (source : CoeffectContext key v) -> lookupBinding @{eq} actor source = Nothing ->
  (next : CoeffectApplied source ** setFresh @{eq} actor item source = Just next)
freshApplication eq actor item source absent with (lookupBinding @{eq} actor source)
  freshApplication eq actor item source absent | Nothing = (_ ** Refl)
  freshApplication eq actor item source absent | Just _ = void (nothingIsNotJust (sym absent))

||| A failed native O-Insert at a well-formed cut reports the actual scope,
||| live declaration, or raw-name guard. It cannot be an unexplained failure
||| of `checkedApplyAction`'s preservation check when all three guards pass.
export
0 diagnoseBlockedInsert : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (actor : name) -> (parent : Parent name) -> (component : Component key value world error) ->
  (cut : SystemState name key value world error) -> registryWellFormed @{ne} @{ke} cut = True ->
  checkedApplyAction @{ne} @{ke} (OInsert actor parent component) cut = Nothing ->
  InsertionObstruction ne actor parent component cut
diagnoseBlockedInsert {name} {key} {world} {error} {value} ne ke actor parent component (MkSystemState ambient source) wf rejected =
  scope (parentPresent {name} {key} {value} {world} {error} @{ne} parent source) Refl
  where
    0 rawSuccess : (next : CoeffectApplied source) ->
      parentPresent {name} {key} {value} {world} {error} @{ne} parent source = True ->
      provisionsDisjointFrom {value} {world} {error} @{ke} (componentProvisions component) (registryFibers {name} {key} {value} {world} {error} source) = True ->
      setFresh @{ne} actor (freshFiber component parent) source = Just next ->
      applyAction @{ne} @{ke} (OInsert actor parent component) (MkSystemState ambient source) =
        Just (OInsertTag, MkSystemState ambient (coeffectAfter next))
    rawSuccess next inScope disjoint fresh = rewrite inScope in rewrite disjoint in rewrite fresh in Refl

    0 successfulGuard : (target : SystemState name key value world error) ->
      applyAction @{ne} @{ke} (OInsert actor parent component) (MkSystemState ambient source) = Just (OInsertTag, target) ->
      checkedApplyAction @{ne} @{ke} (OInsert actor parent component) (MkSystemState ambient source) = Just (OInsertTag, target)
    successfulGuard target ran = rewrite ran in rewrite preservationTheoremProof ne ke (OInsert actor parent component)
      (MkSystemState ambient source) target OInsertTag wf ran in Refl

    0 freshName : parentPresent {name} {key} {value} {world} {error} @{ne} parent source = True ->
      provisionsDisjointFrom {value} {world} {error} @{ke} (componentProvisions component) (registryFibers {name} {key} {value} {world} {error} source) = True ->
      (seen : Maybe (Fiber name key value world error)) -> lookupFiber @{ne} actor source = seen ->
      InsertionObstruction ne actor parent component (MkSystemState ambient source)
    freshName inScope disjoint (Just resident) found = RawNameStillPresent resident found
    freshName inScope disjoint Nothing absent = case freshApplication ne actor (freshFiber component parent) source absent of
      (next ** fresh) => void (nothingIsNotJust (trans (sym rejected)
        (successfulGuard (MkSystemState ambient (coeffectAfter next)) (rawSuccess next inScope disjoint fresh))))

    0 claims : parentPresent {name} {key} {value} {world} {error} @{ne} parent source = True ->
      (clear : Bool) -> provisionsDisjointFrom {value} {world} {error} @{ke} (componentProvisions component) (registryFibers {name} {key} {value} {world} {error} source) = clear ->
      InsertionObstruction ne actor parent component (MkSystemState ambient source)
    claims inScope True disjoint = freshName inScope disjoint (lookupFiber @{ne} actor source) Refl
    claims inScope False blocked = case conflictingRow ke (componentProvisions component) (registryFibers {name} {key} {value} {world} {error} source) blocked of
      (owner ** resident ** shared ** (there, requested, declared)) => BeforeKeyRelease owner shared requested
        (MkLiveDeclaration resident (lookupFromRegistry ne owner resident source there) declared)

    0 scope : (seen : Bool) -> parentPresent {name} {key} {value} {world} {error} @{ne} parent source = seen ->
      InsertionObstruction ne actor parent component (MkSystemState ambient source)
    scope False absent = OutsideParentScope absent
    scope True present = claims present (provisionsDisjointFrom @{ke} (componentProvisions component) (registryFibers {name} {key} {value} {world} {error} source)) Refl

public export
data FreshInsertDelay : {name, key, world, error : Type} -> {value : key -> Type} -> (ne : DecEq name) ->
  Parent name -> {first, cut : SystemState name key value world error} -> Transitions first cut -> Type where
  DelayedByScope : {name, key, world, error : Type} -> {value : key -> Type} -> {ne : DecEq name} -> {parent : name} ->
    {first, cut : SystemState name key value world error} -> {span : Transitions first cut} ->
    FirstScopeBirth ne parent span -> FreshInsertDelay ne (ChildOf parent) span
  DelayedByRelease : {name, key, world, error : Type} -> {value : key -> Type} -> {ne : DecEq name} -> {parent : Parent name} ->
    {first, cut : SystemState name key value world error} -> {span : Transitions first cut} ->
    (owner : name) -> (shared : key) -> FirstDeclarationRelease ne owner shared span -> FreshInsertDelay ne parent span

private
0 readAbsentParent : {name, key, world, error : Type} -> {value : key -> Type} -> (ne : DecEq name) ->
  (owner : name) -> (cut : SystemState name key value world error) ->
  parentPresent {name} {key} {value} {world} {error} @{ne} (ChildOf owner) (registry cut) = False ->
  lookupFiber {name} {key} {value} {world} {error} @{ne} owner (registry cut) = Nothing
readAbsentParent ne owner cut absent with (lookupFiber @{ne} owner (registry cut))
  readAbsentParent ne owner cut absent | Nothing = Refl
  readAbsentParent ne owner cut Refl | Just _ impossible

||| Explain a skipped fresh insertion when it becomes applicable later in an
||| actual checked chronology. A scope delay identifies the intervening birth;
||| a key delay identifies the first actual physical release (not a retire).
||| For a root only the second branch is possible. This is deliberately about
||| failed insertions, not a classification of every search rejection.
export
0 freshInsertDelayWitness : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (actor : name) -> (parent : Parent name) -> (component : Component key value world error) ->
  {first, beforeBirth, afterBirth : SystemState name key value world error} ->
  (span : Transitions first beforeBirth) -> AlignedTransitions name key world error value ne ke span ->
  registryWellFormed @{ne} @{ke} first = True -> lookupFiber {name} {key} {value} {world} {error} @{ne} actor (registry first) = Nothing ->
  checkedApplyAction @{ne} @{ke} (OInsert actor parent component) first = Nothing ->
  (tag : RuleTag) -> checkedApplyAction @{ne} @{ke} (OInsert actor parent component) beforeBirth = Just (tag, afterBirth) ->
  FreshInsertDelay ne parent span
freshInsertDelayWitness {name} {key} {world} {error} {value} ne ke actor parent component {first} {beforeBirth} {afterBirth}
    span aligned wf fresh refused tag born = explain parent born (diagnoseBlockedInsert ne ke actor parent component first wf refused)
  where
    0 explain : (scope : Parent name) -> checkedApplyAction @{ne} @{ke} (OInsert actor scope component) beforeBirth = Just (tag, afterBirth) ->
      InsertionObstruction ne actor scope component first -> FreshInsertDelay ne scope span
    explain Root later (OutsideParentScope Refl) impossible
    explain (ChildOf owner) later (OutsideParentScope missing) = DelayedByScope
      (scopeBirthBeforeUse ne ke owner span aligned (readAbsentParent ne owner first missing) (OInsert actor (ChildOf owner) component) tag NeedsParent later)
    explain scope later (BeforeKeyRelease owner shared wants claim) = DelayedByRelease owner shared
      (declarationReleaseBeforeBirth ne ke owner shared span aligned claim actor scope component tag wants later)
    explain scope later (RawNameStillPresent resident found) = void (nothingIsNotJust (trans (sym fresh) found))

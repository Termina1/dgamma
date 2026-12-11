module DGamma.R227AttachedRootFrame

import DGamma.Core
import DGamma.CP3
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP4DeletionSelectedForeignOrchestration
import DGamma.CP5RankedEarlyApplicabilitySpike
import DGamma.CP5O19InsertionInsertionRowSpike
import DGamma.R227AttachedFirstSource
import Data.List
import Data.List.Elem
import Data.Maybe
import Decidable.Equality

%default total
%unbound_implicits off

||| Only declared provider provisions matter to this native guard; controls/effect rows need not be equal.
public export
rootEntryProvision :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  Binding name (FiberAt name key value world error) -> CoeffectSpec key
rootEntryProvision (Bind _ fiber) = componentProvisions (fiberComponent fiber)

||| The original Boolean scan entails the guard for each actual binding occurrence.
export
0 rootGuardAtEntry :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (keyEq : DecEq key) -> (provision : CoeffectSpec key) -> (source : List (Binding name (FiberAt name key value world error))) ->
  (entry : Binding name (FiberAt name key value world error)) -> Elem entry source ->
  provisionsDisjointFrom {name} {key} {value} {world} {error} @{keyEq} provision source = True ->
  not (provisionOverlap @{keyEq} provision (rootEntryProvision {name} {key} {world} {error} {value} entry)) = True
rootGuardAtEntry {name} {key} {world} {error} {value} keyEq provision [] entry member _ = void (uninhabited member)
rootGuardAtEntry {name} {key} {world} {error} {value} keyEq provision (Bind n fiber :: rest) _ Here observed =
  boolAndLeft (not (provisionOverlap @{keyEq} provision (componentProvisions (fiberComponent fiber))))
    (provisionsDisjointFrom {name} {key} {value} {world} {error} @{keyEq} provision rest) observed
rootGuardAtEntry {name} {key} {world} {error} {value} keyEq provision (Bind n fiber :: rest) entry (There member) observed =
  rootGuardAtEntry {name} {key} {world} {error} {value} keyEq provision rest entry member
    (boolAndRight (not (provisionOverlap @{keyEq} provision (componentProvisions (fiberComponent fiber))))
      (provisionsDisjointFrom {name} {key} {value} {world} {error} @{keyEq} provision rest) observed)

||| Prove the exact native guard from individual entry laws on the actual local registry.
export
0 rootGuardForEntries :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (keyEq : DecEq key) -> (provision : CoeffectSpec key) -> (target : List (Binding name (FiberAt name key value world error))) ->
  ((entry : Binding name (FiberAt name key value world error)) -> Elem entry target -> not (provisionOverlap @{keyEq} provision (rootEntryProvision {name} {key} {world} {error} {value} entry)) = True) ->
  provisionsDisjointFrom {name} {key} {value} {world} {error} @{keyEq} provision target = True
rootGuardForEntries {name} {key} {world} {error} {value} keyEq provision [] _ = Refl
rootGuardForEntries {name} {key} {world} {error} {value} keyEq provision (Bind n fiber :: rest) each =
  boolAndCong (each (Bind n fiber) Here)
    (rootGuardForEntries {name} {key} {world} {error} {value} keyEq provision rest (\entry, later => each entry (There later)))

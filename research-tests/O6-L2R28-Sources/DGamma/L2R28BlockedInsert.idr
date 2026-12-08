module DGamma.L2R28BlockedInsert

import Builtin
import Prelude.Basics
import Prelude.Types
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP3
import DGamma.CP4DeletionSelectedForeignLifecycleAnchorOpen
import DGamma.CP5AvailabilityAwarePlacement
import DGamma.L2R6Iteration
import DGamma.L2R10OrdinalData
import DGamma.L2R16AnchorStates
import DGamma.L2R19IndexedCore
import DGamma.L2R23ChainWord
import DGamma.L2R24Lifetime
import DGamma.L2R24PhysicalRelease
import DGamma.L2R26RawCandidate
import DGamma.L2R26WordBirth
import DGamma.L2R27ImmutableLifetime
import DGamma.L2R27Native
import DGamma.L2R27Program
import Data.Bool
import Data.Fin
import Data.List
import Data.List.Elem
import Data.List.Quantifiers
import Data.Maybe
import Decidable.Equality

%default total
%unbound_implicits off

||| Declaration occupancy is independent of the fiber's retired flag,
||| runtime table, and activity. An actual overlapping member suffices.
export
0 memberBlocksProvisions : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ke : DecEq key) -> (wanted : CoeffectSpec key) -> (child : name) ->
  (observed : Fiber name key value world error) ->
  (entries : List (Binding name (FiberAt name key value world error))) ->
  (0 there : Elem (Bind child observed) entries) ->
  (0 clash : provisionOverlap @{ke} wanted (componentProvisions (fiberComponent observed)) = True) ->
  provisionsDisjointFrom @{ke} {name} {key} {world} {error} {value} wanted entries = False
memberBlocksProvisions ke wanted child observed (_ :: rest) Here clash = rewrite clash in Refl
memberBlocksProvisions {name} {key} {world} {error} {value} ke wanted child observed (Bind selected fiber :: rest) (There later) clash =
  trans (cong (\tailGuard => not (provisionOverlap @{ke} wanted (componentProvisions (fiberComponent fiber))) && tailGuard)
    (memberBlocksProvisions ke wanted child observed rest later clash))
    (andFalseFalse (not (provisionOverlap @{ke} wanted (componentProvisions (fiberComponent fiber)))))

||| A root's actual checked insertion is impossible at a declaration-blocked
||| source cut. Consume the native writer's guard, not a copied snapshot.
export
0 checkedRootRejectsOccupied : {name, key, world, error : Type} -> {value : key -> Type} ->
  {before, afterState : SystemState name key value world error} ->
  (actor : name) -> (component : Component key value world error) -> (edge : Transition before afterState) ->
  (0 label : transitionAction edge = OInsert actor Root component) ->
  (0 blocked : (ke : DecEq key) ->
    DGamma.CP5AvailabilityAwarePlacement.rootDeclaredProvisionsFree name key world error value ke component before = False) -> Void
checkedRootRejectsOccupied {name} {key} {world} {error} {value} {before} {afterState}
  actor component (Fired ne ke action tag checked) label blocked = case label of
    Refl => impossibleInsertion (blocked ke)
      (checkedActionProjects ne ke (OInsert actor Root component) before afterState tag checked)
  where
    0 impossibleInsertion : (0 guard : provisionsDisjointFrom @{ke} {name} {key} {world} {error} {value}
      (componentProvisions component) (registryFibers {name} {key} {world} {error} {value} (registry before)) = False) ->
      (0 raw : applyAction @{ne} @{ke} (OInsert actor Root component) before = Just (tag, afterState)) -> Void
    impossibleInsertion guard raw = absurd (trans (sym raw) (blockedResult guard))
      where
        0 blockedResult : (0 denied : provisionsDisjointFrom @{ke} {name} {key} {world} {error} {value}
          (componentProvisions component) (registryFibers {name} {key} {world} {error} {value} (registry before)) = False) ->
          applyAction @{ne} @{ke} (OInsert actor Root component) before = Nothing
        blockedResult denied = rewrite denied in Refl

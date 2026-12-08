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

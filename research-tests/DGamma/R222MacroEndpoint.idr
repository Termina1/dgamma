module DGamma.R222MacroEndpoint

import DGamma.CP3
import DGamma.Calculus
import DGamma.Metatheory
import DGamma.Core
import DGamma.Coeffects
import DGamma.CP5ConfluenceRenamingCompositionSpike
import DGamma.CP5ConfluenceDeletionChainSpike
import DGamma.CP5O20EndpointRebaseBoundarySpike
import DGamma.R222MacroOccurrence
import Data.List
import Data.Maybe
import Decidable.Equality

%default total
%unbound_implicits off

0 macroControlCompose : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ab, bc : NameBijection name) -> {x, y, z : Maybe (Fiber name key value world error)} ->
  MaybeFiberRelatedBy ab x y -> MaybeFiberRelatedBy bc y z ->
  MaybeFiberRelatedBy (composeNameBijection ab bc) x z
macroControlCompose ab bc RenamedAbsent RenamedAbsent = RenamedAbsent
macroControlCompose {name} {key} {world} {error} {value} ab bc
  (RenamedPresent (RenamedFibers ap _ ar _ at _ al _ parents retired lifecycle))
  (RenamedPresent (RenamedFibers _ cp _ cr _ ct _ cl nextParents nextRetired nextLifecycle)) =
    RenamedPresent (RenamedFibers ap cp ar cr at ct al cl
      (composeParents parents nextParents) (trans retired nextRetired)
      (composeLife lifecycle nextLifecycle))
  where
    0 composeParents : {x, y, z : Parent name} -> ParentRelatedBy ab x y ->
      ParentRelatedBy bc y z -> ParentRelatedBy (composeNameBijection ab bc) x z
    composeParents RootsRelated RootsRelated = RootsRelated
    composeParents (ChildrenRelated p) (ChildrenRelated later) =
      ChildrenRelated (trans (cong (renameForward bc) p) later)

    0 composeViews : {deps : List key} -> {u, v, w : View name deps} ->
      ViewRelatedBy ab u v -> ViewRelatedBy bc v w -> ViewRelatedBy (composeNameBijection ab bc) u w
    composeViews {u} first second = trans (splitWord (viewProviders u))
      (trans (cong (map (renameForward bc)) first) second)
      where
        0 splitWord : (xs : List name) -> map (renameForward (composeNameBijection ab bc)) xs =
          map (renameForward bc) (map (renameForward ab) xs)
        splitWord [] = Refl
        splitWord (x :: xs) = cong (renameForward bc (renameForward ab x) ::) (splitWord xs)

    0 composeLife : {deps : List key} -> {provision : CoeffectSpec key} ->
      {x, y, z : Lifecycle key value world error name deps provision} ->
      LifecycleRelatedBy ab x y -> LifecycleRelatedBy bc y z ->
      LifecycleRelatedBy (composeNameBijection ab bc) x z
    composeLife (RenamedInactive old) (RenamedInactive new) = RenamedInactive (trans old new)
    composeLife (RenamedReloading rem acc view) (RenamedReloading rem' acc' view') =
      RenamedReloading (trans rem rem') (\s => localStateRuntimeTransitive (acc s) (acc' s))
        (composeViews view view')
    composeLife (RenamedActive acc view) (RenamedActive acc' view') =
      RenamedActive {error} (\s => localStateRuntimeTransitive (acc s) (acc' s)) (composeViews view view')
    composeLife (RenamedUnloading acc view old) (RenamedUnloading acc' view' new) =
      RenamedUnloading (\s => localStateRuntimeTransitive (acc s) (acc' s))
        (composeViews view view') (trans old new)

export
0 macroEndpointIdentity : {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (state : SystemState name key value world error) ->
  SystemEquivalentByRenaming name key world error value nameEq keyEq identityNameBijection state state
macroEndpointIdentity {name} {key} {world} {error} {value} nameEq keyEq state =
  MkSystemEquivalentByRenaming Refl (\n, k => Refl)
    (\n => o20IdentityMaybeFiber (lookupFiber {name} {key} {world} {error} {value} @{nameEq} n (registry state)))

||| Both endpoint proofs query the intermediate at one name: the forward
||| image of this input under the first map. No replacement world is chosen.
export
0 macroEndpointCompose : {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (ab, bc : NameBijection name) ->
  {left, middle, right : SystemState name key value world error} ->
  SystemEquivalentByRenaming name key world error value nameEq keyEq ab left middle ->
  SystemEquivalentByRenaming name key world error value nameEq keyEq bc middle right ->
  SystemEquivalentByRenaming name key world error value nameEq keyEq (composeNameBijection ab bc) left right
macroEndpointCompose nameEq keyEq ab bc l r = MkSystemEquivalentByRenaming
  (trans (renamedAmbient l) (renamedAmbient r))
  (\n, k => trans (renamedTables l n k) (renamedTables r (renameForward ab n) k))
  (\n => macroControlCompose ab bc (renamedControls l n) (renamedControls r (renameForward ab n)))

||| Only the reusable compositional boundary kernel: the actual endpoint
||| relation, literally shared external inputs, and two physical directions.
||| It says nothing about selected adjacency or success of native replay.
public export
record MacroBoundaryKernel
  (name, key, world, error : Type) (value : key -> Type)
  (nameEq : DecEq name) (keyEq : DecEq key)
  (names : NameBijection name) (coords : NameBijection Nat)
  {first, l, r : SystemState name key value world error}
  (left : Transitions first l) (right : Transitions first r) where
  constructor MkMacroBoundaryKernel
  0 macroEdgeOccurrences : MacroOccurrenceTransport name key world error value names coords left right
  0 macroEdgeLiteralInputs : SameExternalOrchestration nameEq left right
  0 macroEdgeEndpoint : SystemEquivalentByRenaming name key world error value nameEq keyEq names l r

export
0 macroBoundaryIdentity : {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  {first, end : SystemState name key value world error} -> (trace : Transitions first end) ->
  MacroBoundaryKernel name key world error value nameEq keyEq identityNameBijection identityNameBijection trace trace
macroBoundaryIdentity {end} nameEq keyEq trace = MkMacroBoundaryKernel
  (macroOccurrenceIdentity trace) (sameExternalOrchestrationReflexiveSpike nameEq trace)
  (macroEndpointIdentity nameEq keyEq end)

export
0 macroBoundaryCompose : {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  {first, l, m, r : SystemState name key value world error} ->
  {left : Transitions first l} -> {middle : Transitions first m} -> {right : Transitions first r} ->
  (ab, bc : NameBijection name) -> (pq, qr : NameBijection Nat) ->
  (xy : MacroBoundaryKernel name key world error value nameEq keyEq ab pq left middle) ->
  (yz : MacroBoundaryKernel name key world error value nameEq keyEq bc qr middle right) ->
  MacroBoundaryKernel name key world error value nameEq keyEq (composeNameBijection ab bc)
    (composeNameBijection pq qr) left right
macroBoundaryCompose nameEq keyEq ab bc pq qr xy yz = MkMacroBoundaryKernel
  (macroOccurrenceCompose ab bc pq qr (macroEdgeOccurrences xy) (macroEdgeOccurrences yz))
  (sameExternalOrchestrationTransitiveSpike nameEq (macroEdgeLiteralInputs xy) (macroEdgeLiteralInputs yz))
  (macroEndpointCompose nameEq keyEq ab bc (macroEdgeEndpoint xy) (macroEdgeEndpoint yz))

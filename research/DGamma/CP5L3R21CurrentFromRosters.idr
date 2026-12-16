module DGamma.CP5L3R21CurrentFromRosters

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import Decidable.Equality

%default total
%unbound_implicits off

||| Adapt bilateral transport on observable generation rosters to an
||| arbitrary accepted native tree. Live-root fixedness must already refer
||| to the actual registries; no vestigial or endpoint-equivalence oracle
||| is read. The result retains the exact supplied raw map.
public export
0 l3r21CurrentFromRosters :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {historical : RegistrationGenerationBijection name} ->
  {leftFirst, leftEnd, rightFirst, rightEnd : SystemState name key value world error} ->
  {left : Transitions leftFirst leftEnd} -> {right : Transitions rightFirst rightEnd} ->
  (tree : RegistrationCorrespondenceByGeneration nameEq historical left right) ->
  (raw : NameBijection name) -> {rosterL, rosterR : GenerationEnvironment name} ->
  (0 actualL : leftFinalGenerations tree = rosterL) ->
  (0 actualR : rightFinalGenerations tree = rosterR) ->
  (0 rootL : (actor : name) -> (fiber : Fiber name key value world error) ->
    lookupFiber {name} {key} {value} {world} {error} @{nameEq} actor (registry leftEnd) = Just fiber ->
    fiberParent fiber = Root -> renameForward raw actor = actor) ->
  (0 rootR : (actor : name) -> (fiber : Fiber name key value world error) ->
    lookupFiber {name} {key} {value} {world} {error} @{nameEq} actor (registry rightEnd) = Just fiber ->
    fiberParent fiber = Root -> renameBackward raw actor = actor) ->
  (0 forward : (actor : name) -> (stamp : RegistrationGeneration name) ->
    lookupCurrentGeneration @{nameEq} actor rosterL = Just stamp ->
    (target : RegistrationGeneration name ** (generationForward historical stamp = target,
      lookupCurrentGeneration @{nameEq} (renameForward raw actor) rosterR = Just target))) ->
  (0 backward : (actor : name) -> (stamp : RegistrationGeneration name) ->
    lookupCurrentGeneration @{nameEq} actor rosterR = Just stamp ->
    (target : RegistrationGeneration name ** (generationBackward historical stamp = target,
      lookupCurrentGeneration @{nameEq} (renameBackward raw actor) rosterL = Just target))) ->
  (current : CurrentEndpointRenaming nameEq keyEq historical left right tree ** currentNameBijection current = raw)
l3r21CurrentFromRosters {nameEq} {keyEq} {historical} {leftEnd} {rightEnd} {left} {right} tree raw actualL actualR rootL rootR forward backward =
  (MkCurrentEndpointRenaming {nameEq} {keyEq} {generationRenaming = historical}
    {leftFinal = leftEnd} {rightFinal = rightEnd} {left} {right} {registrations = tree} raw rootL rootR
    (\actor, stamp, found => case forward actor stamp
      (trans (sym (cong (lookupCurrentGeneration @{nameEq} actor) actualL)) found) of
        (target ** (mapped, read)) => Right (target ** (mapped,
          trans (cong (lookupCurrentGeneration @{nameEq} (renameForward raw actor)) actualR) read)))
    (\actor, stamp, found => case backward actor stamp
      (trans (sym (cong (lookupCurrentGeneration @{nameEq} actor) actualR)) found) of
        (target ** (mapped, read)) => Right (target ** (mapped,
          trans (cong (lookupCurrentGeneration @{nameEq} (renameBackward raw actor)) actualL) read))) ** Refl)

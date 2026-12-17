module DGamma.R227EmptyRootSyntax

import DGamma.CP3
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP5O19OriginalBlockClassSpike
import DGamma.CP5O19SurfaceSpike
import DGamma.R224LegacySyntax
import Data.List
import Data.List.Elem
import Data.Bool
import Decidable.Equality

%default total
%unbound_implicits off

||| Native right identity at the exact dependent cut; not a word equality.
public export
0 emptyRootRightIdentity : {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, end : SystemState name key value world error} -> (core : Transitions first end) ->
  appendTransitions core NoTransitions = core
emptyRootRightIdentity NoTransitions = Refl
emptyRootRightIdentity (MoreTransitions step rest) =
  cong (MoreTransitions step) (emptyRootRightIdentity rest)

||| Recognize legacy cores also under an actual empty forced-root wrapper.
||| No nonempty root/control or owned child control is accepted here.
public export
0 legacyEmptyWrapperSyntax :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {actor : name} ->
  {first, end : SystemState name key value world error} -> {body : Transitions first end} ->
  ActorLifecycleOnly nameEq actor body -> Bool
legacyEmptyWrapperSyntax (ActorWithoutForcedRoots _ grammar) = legacyCoreSyntax grammar
legacyEmptyWrapperSyntax (ActorWithForcedRoots _ grammar NoTransitions _) = legacyCoreSyntax grammar
legacyEmptyWrapperSyntax (ActorWithForcedRoots _ _ (MoreTransitions _ _) _) = False

||| Interpret the newly accepted source wrapper on its own dependent body.
public export
0 legacyFromEmptyWrapperSyntax :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {actor : name} ->
  {first, end : SystemState name key value world error} -> {body : Transitions first end} ->
  (grammar : ActorLifecycleOnly nameEq actor body) ->
  legacyEmptyWrapperSyntax grammar = True -> LegacyActorOnly actor body
legacyFromEmptyWrapperSyntax (ActorWithoutForcedRoots _ grammar) marked =
  legacyCoreFromSyntax grammar marked
legacyFromEmptyWrapperSyntax {actor} (ActorWithForcedRoots core grammar NoTransitions _) marked =
  replace {p = LegacyActorOnly actor} (sym (emptyRootRightIdentity core))
    (legacyCoreFromSyntax grammar marked)
legacyFromEmptyWrapperSyntax (ActorWithForcedRoots _ _ (MoreTransitions _ _) _) Refl impossible

||| Every passing core has an excluded OLD but accepted NEW original wrapper.
||| This is strict constructor recognition, not a new operational action.
export
0 emptyWrapperIsStrict :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {actor : name} ->
  {first, end : SystemState name key value world error} -> (core : Transitions first end) ->
  (grammar : ActorLifecycleCore nameEq actor core) -> legacyCoreSyntax grammar = True ->
  (legacyEmptyWrapperSyntax (ActorWithForcedRoots core grammar NoTransitions ForcedBundleEnd) = True,
   legacyBodySyntax (ActorWithForcedRoots core grammar NoTransitions ForcedBundleEnd) = False)
emptyWrapperIsStrict core grammar recognized = (recognized, Refl)

||| Compute the legacy-capital eliminator from original nominal grammar.
public export
0 emptyWrapperLegacyBodies :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {order : List name} ->
  {initial, finalState : SystemState name key value world error} -> {source : Transitions initial finalState} ->
  (blocks : ActorBlockDecomposition name key world error value nameEq keyEq order source) ->
  (accepted : (actor : name) -> (member : Elem actor order) ->
    legacyEmptyWrapperSyntax (blockActorOnly (decomposedBlock blocks actor member)) = True) ->
  (actor : name) -> (member : Elem actor order) ->
  LegacyActorOnly actor (blockBody (decomposedBlock blocks actor member))
emptyWrapperLegacyBodies blocks accepted actor member =
  legacyFromEmptyWrapperSyntax (blockActorOnly (decomposedBlock blocks actor member)) (accepted actor member)

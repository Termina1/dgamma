module DGamma.R225LegacyGeneratedConsumer

import DGamma.Core
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP3
import DGamma.CP5O19SurfaceSpike
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5ConfluenceRenamingCompositionSpike
import DGamma.R222MacroOccurrence
import DGamma.R222MacroEndpoint
import DGamma.R225LegacyLayoutProducer
import DGamma.R225LegacyMacroReplay
import Data.List
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

||| A generated child readout on the actual other trace. The indexed label
||| retains its exact child, parent and component, and the stamp comes from
||| the returned native occurrence, not a key lookup.
public export
record LegacyGeneratedImage
  (name, key, world, error : Type) (value : key -> Type) (position : Nat -> Nat)
  {initial, fromEnd, toEnd : SystemState name key value world error}
  {from : Transitions initial fromEnd} {to : Transitions initial toEnd}
  {child, parent : name} {component : Component key value world error}
  (birth : LocatedActionOccurrence (OInsert child (ChildOf parent) component) from) where
  constructor MkLegacyGeneratedImage
  returnedChildBirth : LocatedActionOccurrence (OInsert child (ChildOf parent) component) to
  0 returnedChildPosition : locatedActionOrdinal returnedChildBirth = position (locatedActionOrdinal birth)
  0 returnedChildTag : transitionTag (locatedTransition returnedChildBirth) = transitionTag (locatedTransition birth)
  0 returnedChildStamp : MkRegistrationGeneration child (position (locatedActionOrdinal birth)) =
    locatedRegistrationGeneration returnedChildBirth

||| One actual macro image, retyped to the original typed generated label.
||| Its readout retains the actual ordinal, tag and generation.
export
0 legacyGeneratedBackStep :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {protocol : RegistrationProtocol key value world error} ->
  {before, after : List name} -> {swap : AdjacentActorOrderSwap name before after} ->
  {initial, sourceLast, targetLast : SystemState name key value world error} ->
  {source : Transitions initial sourceLast} -> {target : Transitions initial targetLast} ->
  {left : LocatedOpenEpisodeBlock name key world error value nameEq keyEq (actorLeft swap) source} ->
  {right : LocatedOpenEpisodeBlock name key world error value nameEq keyEq (actorRight swap) source} ->
  {coordinates : NameBijection Nat} ->
  (step : LegacyCursorLayoutResult name key world error value nameEq keyEq protocol swap source target left right coordinates) ->
  {child, parent : name} -> {component : Component key value world error} ->
  (birth : LocatedActionOccurrence (OInsert child (ChildOf parent) component) target) ->
  LegacyGeneratedImage name key world error value (renameBackward coordinates) {from = target} {to = source} birth
legacyGeneratedBackStep {coordinates} step birth =
  case macroBackwardBirth identityNameBijection coordinates (macroEdgeOccurrences (cursorLegacyKernel step)) birth of
    (arrived ** (same, tag, stamp)) => MkLegacyGeneratedImage arrived
      (trans same (arrivedOrdinal (toMacroLeft (macroEdgeOccurrences (cursorLegacyKernel step)) birth))) tag stamp

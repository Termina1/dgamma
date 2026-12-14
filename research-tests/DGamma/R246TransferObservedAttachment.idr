module DGamma.R246TransferObservedAttachment

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.Metatheory
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5O19AttachedPairsSpike
import DGamma.CP5O19ExpandedControlReplaySpike
import DGamma.R246ControlBirthReadback
import DGamma.R246RebuildObservedAttachment
import Data.List.Elem
import Data.Maybe
import Decidable.Equality

%default total
%unbound_implicits off

||| Transfer the actual source attachment at a reached Retire/Remove.
||| Name and row authentication reconcile the source classification with
||| the replay packet. Root controls retain EXACTLY their original roster
||| and membership, not a rebuilt forcing justification on a new core.
public export
0 r246TransferObservedAttachment :
  {name, key, world, error : Type} -> {value : key -> Type} -> {nameEq : DecEq name} ->
  {initial, sourceEnd, targetEnd, coreFirst, coreLast : SystemState name key value world error} ->
  {source : Transitions initial sourceEnd} -> {target : Transitions initial targetEnd} ->
  {core : Transitions coreFirst coreLast} -> {map : ActionRegistrationReplayCorrespondence name key world error value source target} ->
  (owner, controlled : name) -> {action : Action name key value world error} -> (control : O19LocalControl controlled action) ->
  {reached : LocatedActionOccurrence action target} ->
  R246ControlBirthReadback name key world error value nameEq map controlled reached ->
  O19AttachedEdge name key world error value nameEq owner core (locatedTransition (replayActionOrigin map reached)) ->
  O19AttachedEdge name key world error value nameEq owner core (locatedTransition reached)
r246TransferObservedAttachment {name} {key} {world} {error} {value} {nameEq} {core} {map} owner controlled {action} control {reached} readback original =
  classify original
  where
    0 notLifecycle : {request : Action name key value world error} -> O19LocalControl controlled request ->
      Not (isLifecycleAction request = True)
    notLifecycle LocalRetire yes = case yes of Refl impossible
    notLifecycle LocalRemove yes = case yes of Refl impossible

    0 sameOwner : (request : Action name key value world error) ->
      transitionAction (locatedTransition (replayActionOrigin map reached)) = request ->
      controlled = actionOwner request
    sameOwner request labelled = trans (sym (o19ControlOwner control))
      (cong actionOwner (trans (sym (locatedAction (replayActionOrigin map reached))) labelled))

    0 oldParent : (other : name) -> (fiber : Fiber name key value world error) -> controlled = other ->
      lookupFiber @{nameEq} other (registry (actionBeforeState (replayActionOrigin map reached))) = Just fiber ->
      (parent : Parent name) -> fiberParent fiber = parent -> fiberParent (controlOldRow readback) = parent
    oldParent other fiber same found parent classified =
      trans (cong fiberParent (justInjective (trans (sym (controlOldFound readback))
        (trans (cong (\owner => lookupFiber @{nameEq} owner (registry (actionBeforeState (replayActionOrigin map reached)))) same) found)))) classified

    0 classify : O19AttachedEdge name key world error value nameEq owner core (locatedTransition (replayActionOrigin map reached)) ->
      O19AttachedEdge name key world error value nameEq owner core (locatedTransition reached)
    classify (AttachedLifecycle life _) = void (notLifecycle control
      (trans (sym (cong isLifecycleAction (locatedAction (replayActionOrigin map reached)))) life))
    classify (AttachedChildInsert child component inserted) = void (o19ControlRejectsInsertion control child (ChildOf owner) component
      (trans (sym (locatedAction (replayActionOrigin map reached))) inserted))
    classify (AttachedChildRetire child fiber found parent labelled) =
      r246RebuildObservedAttachment owner controlled [] control readback
        (Left (oldParent child fiber (sameOwner (ORetire child) labelled) found (ChildOf owner) parent))
    classify (AttachedChildRemove child fiber found parent labelled) =
      r246RebuildObservedAttachment owner controlled [] control readback
        (Left (oldParent child fiber (sameOwner (ORemove child) labelled) found (ChildOf owner) parent))
    classify (AttachedRootInsert root component _ inserted _) = void (o19ControlRejectsInsertion control root Root component
      (trans (sym (locatedAction (replayActionOrigin map reached))) inserted))
    classify (AttachedRootRetire root fiber priorRoots bundled found parent labelled) =
      r246RebuildObservedAttachment owner controlled priorRoots control readback
        (Right (oldParent root fiber (sameOwner (ORetire root) labelled) found Root parent,
          replace {p = \selected => Elem selected priorRoots} (sym (sameOwner (ORetire root) labelled)) bundled))
    classify (AttachedRootRemove root fiber priorRoots bundled found parent labelled) =
      r246RebuildObservedAttachment owner controlled priorRoots control readback
        (Right (oldParent root fiber (sameOwner (ORemove root) labelled) found Root parent,
          replace {p = \selected => Elem selected priorRoots} (sym (sameOwner (ORemove root) labelled)) bundled))

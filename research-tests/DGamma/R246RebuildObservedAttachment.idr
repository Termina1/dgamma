module DGamma.R246RebuildObservedAttachment

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5O19AttachedPairsSpike
import DGamma.CP5O19ExpandedControlReplaySpike
import DGamma.R246ControlBirthReadback
import Data.List.Elem
import Decidable.Equality

%default total
%unbound_implicits off

||| Rebuild a checked attachment on the reached control using its own
||| observed fiber. An attached child retains the original owner. A root
||| control retains membership in the SAME original prior-root roster;
||| this is not construction of a reached forcing/release history.
public export
0 r246RebuildObservedAttachment :
  {name, key, world, error : Type} -> {value : key -> Type} -> {nameEq : DecEq name} ->
  {initial, sourceEnd, targetEnd, coreFirst, coreLast : SystemState name key value world error} ->
  {source : Transitions initial sourceEnd} -> {target : Transitions initial targetEnd} ->
  {core : Transitions coreFirst coreLast} -> {map : ActionRegistrationReplayCorrespondence name key world error value source target} ->
  (owner, controlled : name) -> (0 priorRoots : List name) ->
  {action : Action name key value world error} -> (classification : O19LocalControl controlled action) ->
  {reached : LocatedActionOccurrence action target} ->
  (readback : R246ControlBirthReadback name key world error value nameEq map controlled reached) ->
  Either (fiberParent (controlOldRow readback) = ChildOf owner)
    (fiberParent (controlOldRow readback) = Root, Elem controlled priorRoots) ->
  O19AttachedEdge name key world error value nameEq owner core (locatedTransition reached)
r246RebuildObservedAttachment owner controlled priorRoots LocalRetire {reached} readback (Left parent) =
  AttachedChildRetire controlled (controlNewRow readback) (controlNewFound readback)
    (trans (sym (cong fst (controlImmutable readback))) parent) (locatedAction reached)
r246RebuildObservedAttachment owner controlled priorRoots LocalRemove {reached} readback (Left parent) =
  AttachedChildRemove controlled (controlNewRow readback) (controlNewFound readback)
    (trans (sym (cong fst (controlImmutable readback))) parent) (locatedAction reached)
r246RebuildObservedAttachment owner controlled priorRoots LocalRetire {reached} readback (Right (parent, bundled)) =
  AttachedRootRetire controlled (controlNewRow readback) priorRoots bundled (controlNewFound readback)
    (trans (sym (cong fst (controlImmutable readback))) parent) (locatedAction reached)
r246RebuildObservedAttachment owner controlled priorRoots LocalRemove {reached} readback (Right (parent, bundled)) =
  AttachedRootRemove controlled (controlNewRow readback) priorRoots bundled (controlNewFound readback)
    (trans (sym (cong fst (controlImmutable readback))) parent) (locatedAction reached)

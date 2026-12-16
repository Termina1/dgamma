module DGamma.CP5L3R17RelatedInactiveRows

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3

%default total
%unbound_implicits off

||| Build ordinary control from aligned birth components and independently
||| read phase/retirement. Parent transport is a downstream raw-map obligation,
||| not a way to identify births. Neither table is replaced or equated.
public export
0 l3r17RelatedInactiveRows :
  (raw : NameBijection Nat) -> (left, right : Maybe (Fiber Nat Void (const Unit) Unit Void)) ->
  (componentL, componentR : Component Void (const Unit) Unit Void) -> componentL = componentR ->
  (parentL, parentR : Parent Nat) -> ParentRelatedBy raw parentL parentR ->
  (mark : Bool) ->
  (tableL : OwnedTable Void (const Unit) (componentProvisions componentL)) ->
  (tableR : OwnedTable Void (const Unit) (componentProvisions componentR)) ->
  left = Just (MkFiber componentL parentL mark tableL (Inactive Nothing)) ->
  right = Just (MkFiber componentR parentR mark tableR (Inactive Nothing)) ->
  MaybeFiberRelatedBy raw left right
l3r17RelatedInactiveRows raw left right componentL _ Refl parentL parentR parentMap mark tableL tableR leftRead rightRead =
  replace {p = \row => MaybeFiberRelatedBy raw row right} (sym leftRead)
    (replace {p = MaybeFiberRelatedBy raw (Just (MkFiber componentL parentL mark tableL (Inactive Nothing)))}
      (sym rightRead) (RenamedPresent (RenamedFibers parentL parentR mark mark tableL tableR
        (Inactive Nothing) (Inactive Nothing) parentMap Refl (RenamedInactive Refl))))

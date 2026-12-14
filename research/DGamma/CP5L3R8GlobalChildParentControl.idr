module DGamma.CP5L3R8GlobalChildParentControl

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP4Support
import DGamma.CP5L3R5FiberRelationMetadata
import DGamma.CP5L3R8ChildfulPresentControl
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| Global control at EVERY original name propagates ordinary control from
||| a child to its actual parents. A child row by itself does not assert
||| equality of the parent components: that equality comes from the NEXT row.
export
0 l3r8GlobalChildParentControl :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {leftFirst, leftEnd, rightFirst, rightEnd : SystemState name key value world error} ->
  {left : Transitions leftFirst leftEnd} -> {right : Transitions rightFirst rightEnd} ->
  {mapping : RegistrationGenerationBijection name} ->
  {registrations : RegistrationCorrespondenceByGeneration nameEq mapping left right} ->
  (renaming : NameBijection name) ->
  (0 ranksL : RegistryParentRanksIncrease protocol nameEq leftEnd) ->
  (0 ranksR : RegistryParentRanksIncrease protocol nameEq rightEnd) ->
  (0 controls : (actor : name) -> EndpointFiberRelatedModuloVestigial name key world error value nameEq keyEq registrations renaming actor) ->
  (child, parentL, parentR : name) -> (lf, rf : Fiber name key value world error) ->
  (0 foundL : lookupFiber @{nameEq} child (registry leftEnd) = Just lf) ->
  (0 foundR : lookupFiber @{nameEq} (renameForward renaming child) (registry rightEnd) = Just rf) ->
  (0 ownsL : fiberParent lf = ChildOf parentL) ->
  (0 ownsR : fiberParent rf = ChildOf parentR) ->
  (0 related : FiberRelatedBy renaming lf rf) ->
  (lhs : ParentRankWitness protocol nameEq leftEnd parentL child lf **
   rhs : ParentRankWitness protocol nameEq rightEnd parentR (renameForward renaming child) rf **
   (renameForward renaming parentL = parentR, FiberRelatedBy renaming (parentFiber lhs) (parentFiber rhs)))
l3r8GlobalChildParentControl {name} {key} {world} {error} {value} {nameEq} {leftEnd} {rightEnd}
  renaming ranksL ranksR controls child parentL parentR lf rf foundL foundR ownsL ownsR related =
  case replace {p = \roles => ParentRelatedBy renaming (fst roles) (snd roles)}
    (cong2 (,) ownsL ownsR) (snd (l3r5FiberRelationMetadata related)) of
    ChildrenRelated paired =>
      case (ranksL parentL child lf foundL ownsL, ranksR parentR (renameForward renaming child) rf foundR ownsR) of
        (lhs, rhs) => (lhs ** rhs ** (paired,
          l3r8ChildfulPresentControl {renaming} parentL child (parentFiber lhs) (parentFiber rhs) lf
            (parentFound lhs) (trans (cong (\owner => lookupFiber {name} {key} {value} {world} {error}
              @{nameEq} owner (registry rightEnd)) paired) (parentFound rhs)) foundL ownsL (controls parentL)))

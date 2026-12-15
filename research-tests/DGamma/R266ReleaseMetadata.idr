module DGamma.R266ReleaseMetadata

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.R246ControlBirthReadback
import DGamma.R266ReleaseOccurrence
import DGamma.R266ReleaseOldRow
import Data.List.Elem
import Decidable.Equality

%default total
%unbound_implicits off

||| Only after the native trace links the same generation's rows, use
||| their immutable fields to transport the precise shared provision.
||| This does not transport retirement, idleness, or childlessness.
public export
0 r266ReleaseMetadata : {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} -> {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {initial, sourceEnd, targetEnd, first, boundary : SystemState name key value world error} ->
  {source : Transitions initial sourceEnd} -> {target : Transitions initial targetEnd} ->
  {owner : name} -> {core : Transitions first boundary} -> {component : Component key value world error} ->
  {release : AttachedRelease name key world error value nameEq owner core component} ->
  {chain : FiniteAdjacentSwapDerivation name key world error value protocol nameEq keyEq source target} -> {coreStartAt : Nat} ->
  (observed : R266ReleaseOccurrence release chain coreStartAt) ->
  (rows : R246ControlBirthReadback name key world error value nameEq (finiteDerivationOccurrenceCorrespondence chain)
    (releasedChild release) (returnedRemove observed)) ->
  (fiberParent (controlNewRow rows) = ChildOf owner,
   Elem (sharedProvision release) (dependencies (componentProvisions (fiberComponent (controlNewRow rows)))))
r266ReleaseMetadata {release} observed rows =
  (trans (sym (cong fst immutable)) (releaseParent release),
   replace {p = \part => Elem (sharedProvision release) (dependencies (componentProvisions part))}
     (cong snd immutable) (childDeclares release))
  where
    0 immutable : (fiberParent (releasedFiber release), fiberComponent (releasedFiber release)) =
      (fiberParent (controlNewRow rows), fiberComponent (controlNewRow rows))
    immutable = trans (cong (\row => (fiberParent row, fiberComponent row)) (sym (r266ReleaseOldRow observed rows)))
      (controlImmutable rows)

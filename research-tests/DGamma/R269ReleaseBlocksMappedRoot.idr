module DGamma.R269ReleaseBlocksMappedRoot

import Data.List.Elem
import Decidable.Equality
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5UniqueRawNameInsertions
import DGamma.R246ControlBirthReadback
import DGamma.R247LocatedBeforeValid
import DGamma.R247SharedReleaseBlocksInsertion
import DGamma.R266ReleaseOccurrence
import DGamma.R266ReturnedRelease
import DGamma.R269RootChildDistinct

%default total
%unbound_implicits off

||| The selected reached child's declaration blocks insertion of this
||| actual mapped root payload immediately before that Remove. It need
||| not be the latest obstacle, and this says nothing about earlier cuts.
public export
0 r269ReleaseBlocksMappedRoot : {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} -> {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {initial, sourceEnd, targetEnd, first, bound : SystemState name key value world error} ->
  {source : Transitions initial sourceEnd} -> {target : Transitions initial targetEnd} ->
  {owner, root : name} -> {core : Transitions first bound} -> {component : Component key value world error} ->
  {release : AttachedRelease name key world error value nameEq owner core component} ->
  {chain : FiniteAdjacentSwapDerivation name key world error value protocol nameEq keyEq source target} -> {coreAt : Nat} ->
  {observed : R266ReleaseOccurrence release chain coreAt} -> R266ReturnedRelease observed ->
  ReplayInvariantBundle name key world error value protocol nameEq keyEq target ->
  UniqueRawNameInsertions name key world error value nameEq keyEq target ->
  LocatedActionOccurrence (OInsert root Root component) target ->
  provisionsDisjointFrom @{keyEq} {name} {key} {value} {world} {error} (componentProvisions component)
    (registryFibers {name} {key} {value} {world} {error} (registry (actionBeforeState (returnedRemove observed)))) = False
r269ReleaseBlocksMappedRoot {protocol} {nameEq} {keyEq} {release} {root} {component} {observed} returned bundle unique birth =
  r247SharedReleaseBlocksInsertion nameEq keyEq root component
    (MkAttachedRelease (releasedChild release) (controlNewRow (releaseRows returned)) (returnedRemove observed)
      (controlNewFound (releaseRows returned)) (reachedChildParent returned) (sharedProvision release)
      (reachedChildDeclares returned) (originalRootDeclares returned))
    (r269RootChildDistinct unique birth
      (replace {p = \parent => LocatedActionOccurrence
        (OInsert (releasedChild release) parent (fiberComponent (controlNewRow (releaseRows returned)))) target}
        (reachedChildParent returned) (controlNewBirth (releaseRows returned))))
    (r247LocatedBeforeValid protocol nameEq keyEq bundle (returnedRemove observed))

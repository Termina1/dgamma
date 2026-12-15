module DGamma.R266ReturnedRelease

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5O19ExpandedControlReplaySpike
import DGamma.R246ControlBirthReadback
import DGamma.R247ControlPhase
import DGamma.R266ReleaseOccurrence
import DGamma.R266ReleaseStamps
import Data.List.Elem
import Decidable.Equality

%default total
%unbound_implicits off

||| Native ChildOf removal and exact shared provision for this returned
||| occurrence. The attached-root payload here is the original bundle
||| payload; this is not a classification of a returned bundle.
public export
record R266ReturnedRelease
  {name, key, world, error : Type} {value : key -> Type}
  {protocol : RegistrationProtocol key value world error} {nameEq : DecEq name} {keyEq : DecEq key}
  {initial, sourceEnd, targetEnd, first, boundary : SystemState name key value world error}
  {source : Transitions initial sourceEnd} {target : Transitions initial targetEnd}
  {owner : name} {core : Transitions first boundary} {component : Component key value world error}
  {release : AttachedRelease name key world error value nameEq owner core component}
  {chain : FiniteAdjacentSwapDerivation name key world error value protocol nameEq keyEq source target} {coreStartAt : Nat}
  (observed : R266ReleaseOccurrence release chain coreStartAt) where
  constructor MkR266ReturnedRelease
  releaseRows : R246ControlBirthReadback name key world error value nameEq (finiteDerivationOccurrenceCorrespondence chain)
    (releasedChild release) (returnedRemove observed)
  releaseStamps : R266ReleaseStamps observed
  0 reachedRemovePhase : R247ControlPhase nameEq {controlled = releasedChild release} LocalRemove
    (actionBeforeState (returnedRemove observed)) (actionAfterState (returnedRemove observed))
    (transitionTag (locatedTransition (returnedRemove observed))) (controlNewRow releaseRows)
  0 reachedChildParent : fiberParent (controlNewRow releaseRows) = ChildOf owner
  0 reachedChildDeclares : Elem (sharedProvision release) (dependencies (componentProvisions (fiberComponent (controlNewRow releaseRows))))
  0 originalRootDeclares : Elem (sharedProvision release) (dependencies (componentProvisions component))

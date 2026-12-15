module DGamma.R274ReadReleaseBack

import Data.List.Elem
import Data.Maybe
import Decidable.Equality
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.Metatheory
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5O19ExpandedControlReplaySpike
import DGamma.CP5UniqueRawNameInsertions
import DGamma.R246ControlBirthReadback
import DGamma.R246ReadBackControl

%default total
%unbound_implicits off

||| Read back this proposed release's own checked Remove, including its
||| paired current birth observations. Parent and immutable declarations
||| travel through those observations, not through key coincidence.
public export
0 r274ReadReleaseBack : {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} -> {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {initial, sourceEnd, targetEnd, start, end : SystemState name key value world error} ->
  {source : Transitions initial sourceEnd} -> {target : Transitions initial targetEnd} ->
  {owner : name} -> {body : Transitions start end} -> {component : Component key value world error} ->
  (chain : FiniteAdjacentSwapDerivation name key world error value protocol nameEq keyEq source target) ->
  ReplayInvariantBundle name key world error value protocol nameEq keyEq source ->
  ReplayInvariantBundle name key world error value protocol nameEq keyEq target ->
  UniqueRawNameInsertions name key world error value nameEq keyEq source ->
  (release : AttachedRelease name key world error value nameEq owner body component) ->
  (hit : LocatedActionOccurrence (ORemove (releasedChild release)) target) ->
  actionBeforeState hit = actionBeforeState (releaseOccurrence release) ->
  (rows : R246ControlBirthReadback name key world error value nameEq (finiteDerivationOccurrenceCorrespondence chain)
    (releasedChild release) hit **
    (fiberParent (controlOldRow rows) = ChildOf owner,
     Elem (sharedProvision release) (dependencies (componentProvisions (fiberComponent (controlOldRow rows))))))
r274ReadReleaseBack {protocol} {nameEq} {keyEq} chain old reached unique release hit cut =
  check (r246ReadBackControl protocol nameEq keyEq chain old reached unique (releasedChild release) LocalRemove hit)
  where
    0 check : (rows : R246ControlBirthReadback name key world error value nameEq (finiteDerivationOccurrenceCorrespondence chain)
      (releasedChild release) hit) ->
      (rows : R246ControlBirthReadback name key world error value nameEq (finiteDerivationOccurrenceCorrespondence chain)
        (releasedChild release) hit **
        (fiberParent (controlOldRow rows) = ChildOf owner,
         Elem (sharedProvision release) (dependencies (componentProvisions (fiberComponent (controlOldRow rows))))))
    check rows = compareRow rows (justInjective (trans (sym (controlNewFound rows))
      (replace {p = \state => lookupFiber @{nameEq} (releasedChild release) (registry state) = Just (releasedFiber release)}
        (sym cut) (releaseFound release))))
      where
        0 compareRow : (actual : R246ControlBirthReadback name key world error value nameEq (finiteDerivationOccurrenceCorrespondence chain)
          (releasedChild release) hit) -> controlNewRow actual = releasedFiber release ->
          (rows : R246ControlBirthReadback name key world error value nameEq (finiteDerivationOccurrenceCorrespondence chain)
            (releasedChild release) hit **
            (fiberParent (controlOldRow rows) = ChildOf owner,
             Elem (sharedProvision release) (dependencies (componentProvisions (fiberComponent (controlOldRow rows))))))
        compareRow actual same = (actual **
          (trans (cong fst (controlImmutable actual)) (trans (cong fiberParent same) (releaseParent release)),
           replace {p = \declared => Elem (sharedProvision release) (dependencies (componentProvisions declared))}
             (sym (trans (cong snd (controlImmutable actual)) (cong fiberComponent same))) (childDeclares release)))

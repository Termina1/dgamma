module DGamma.R266ReleaseOldRow

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.Metatheory
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.R246ControlBirthReadback
import DGamma.R266ReleaseOccurrence
import Data.Maybe
import Decidable.Equality

%default total
%unbound_implicits off

||| The linked old row is the original release's own row, by equal cuts
||| and uniqueness of lookup, not by comparing function-valued fibers.
public export
0 r266ReleaseOldRow : {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} -> {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {initial, sourceEnd, targetEnd, first, boundary : SystemState name key value world error} ->
  {source : Transitions initial sourceEnd} -> {target : Transitions initial targetEnd} ->
  {owner : name} -> {core : Transitions first boundary} -> {component : Component key value world error} ->
  {release : AttachedRelease name key world error value nameEq owner core component} ->
  {chain : FiniteAdjacentSwapDerivation name key world error value protocol nameEq keyEq source target} -> {coreStartAt : Nat} ->
  (observed : R266ReleaseOccurrence release chain coreStartAt) ->
  (rows : R246ControlBirthReadback name key world error value nameEq (finiteDerivationOccurrenceCorrespondence chain)
    (releasedChild release) (returnedRemove observed)) -> controlOldRow rows = releasedFiber release
r266ReleaseOldRow {nameEq} {release} observed rows = justInjective
  (trans (sym (controlOldFound rows))
    (replace {p = \state => lookupFiber @{nameEq} (releasedChild release) (registry state) = Just (releasedFiber release)}
      (sym (originalRemoveCut observed)) (releaseFound release)))

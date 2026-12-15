module DGamma.R269ReleaseImage

import Data.Nat
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.R266ReleaseOccurrence
import DGamma.R269Sweep
import DGamma.R269SweepCrossedImage
import DGamma.R269SweepSuffixImage

%default total
%unbound_implicits off

||| Follow exactly the selected ChildOf release. It either moved once
||| across the pending root, or remains at its original physical slot.
public export
0 r269ReleaseImage : {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} -> {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {initial, sourceEnd, targetEnd, first, boundary : SystemState name key value world error} ->
  {source : Transitions initial sourceEnd} -> {target : Transitions initial targetEnd} ->
  {owner : name} -> {core : Transitions first boundary} -> {component : Component key value world error} ->
  {release : AttachedRelease name key world error value nameEq owner core component} ->
  {chain : FiniteAdjacentSwapDerivation name key world error value protocol nameEq keyEq source target} ->
  {lo, hi, coreAt : Nat} -> R269Sweep lo hi chain -> (observed : R266ReleaseOccurrence release chain coreAt) ->
  LT lo (coreAt + locatedActionOrdinal (releaseOccurrence release)) ->
  Either (S (locatedActionOrdinal (returnedRemove observed)) = coreAt + locatedActionOrdinal (releaseOccurrence release),
          LT (locatedActionOrdinal (returnedRemove observed)) hi)
         (locatedActionOrdinal (returnedRemove observed) = coreAt + locatedActionOrdinal (releaseOccurrence release),
          LT hi (locatedActionOrdinal (returnedRemove observed)))
r269ReleaseImage {chain} {lo} {hi} {coreAt} {release} sweep observed afterStart =
  locate (coreAt + locatedActionOrdinal (releaseOccurrence release)) afterStart (originalRemoveAt observed)
  where
    0 locate : (at : Nat) -> LT lo at ->
      locatedActionOrdinal (replayActionOrigin (finiteDerivationOccurrenceCorrespondence chain) (returnedRemove observed)) = at ->
      Either (S (locatedActionOrdinal (returnedRemove observed)) = at, LT (locatedActionOrdinal (returnedRemove observed)) hi)
             (locatedActionOrdinal (returnedRemove observed) = at, LT hi (locatedActionOrdinal (returnedRemove observed)))
    locate Z afterRoot _ = absurd afterRoot
    locate (S slot) (LTESucc lower) exact = case isLT slot hi of
      Yes inside => certifyCrossed slot inside (r269SweepCrossedImage sweep (returnedRemove observed) slot lower inside exact)
      No outside => certifyUntouched (S slot) (LTESucc (notLTImpliesGTE outside))
        (r269SweepSuffixImage sweep (returnedRemove observed) (S slot) (LTESucc (notLTImpliesGTE outside)) exact)
      where
        0 certifyCrossed : (candidate : Nat) -> LT candidate hi -> locatedActionOrdinal (returnedRemove observed) = candidate ->
          Either (S (locatedActionOrdinal (returnedRemove observed)) = S candidate,
                  LT (locatedActionOrdinal (returnedRemove observed)) hi)
                 (locatedActionOrdinal (returnedRemove observed) = S candidate, LT hi (locatedActionOrdinal (returnedRemove observed)))
        certifyCrossed candidate inside eq = Left (cong S eq, replace {p = \at => LT at hi} (sym eq) inside)

        0 certifyUntouched : (candidate : Nat) -> LT hi candidate -> locatedActionOrdinal (returnedRemove observed) = candidate ->
          Either (S (locatedActionOrdinal (returnedRemove observed)) = candidate,
                  LT (locatedActionOrdinal (returnedRemove observed)) hi)
                 (locatedActionOrdinal (returnedRemove observed) = candidate, LT hi (locatedActionOrdinal (returnedRemove observed)))
        certifyUntouched candidate outside eq = Right (eq, replace {p = LT hi} (sym eq) outside)

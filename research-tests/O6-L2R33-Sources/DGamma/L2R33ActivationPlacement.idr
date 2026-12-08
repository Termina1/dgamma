module DGamma.L2R33ActivationPlacement

import Builtin
import Prelude.Basics
import Prelude.Interfaces
import Prelude.Types
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP3
import DGamma.L2R10OrdinalData
import DGamma.L2R18ReleaseInterval
import DGamma.L2R23ChainWord
import DGamma.L2R27Native
import DGamma.L2R32PhysicalCuts
import DGamma.L2R33ActivationFixture
import DGamma.L2R33ActivationReplay
import DGamma.L2R33ActivationLicense
import DGamma.L2R33ActivationObservations
import DGamma.L2R33LocatedPrefix
import DGamma.L2R33AppendedLocations
import Data.DPair
import Data.Fin
import Data.List
import Data.List.Quantifiers
import Data.Maybe
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

||| The added checked legs contain only life. Therefore an arbitrary root
||| birth in the whole extended run is necessarily in the physical old run.
export
0 oldBirthInActivations : {0 first, cut : SystemState Nat Bool (\key => Unit) Unit String} ->
  (past : Transitions first cut) -> (ext : LeafActivations cut) ->
  {0 root : Nat} -> {0 comp : Component Bool (\key => Unit) Unit String} ->
  (birth : LocatedActionOccurrence (OInsert root Root comp) (appendTransitions past (activationTrace ext))) ->
  NativePrefixLocation past {tail = activationTrace ext} birth
oldBirthInActivations past ext birth = case classifyNativeAppend past (activationTrace ext) birth of
  Left native => native
  Right newer => case nativeLocationInSuffix past (activationTrace ext) birth newer of
    MkNativeSuffixLocation between _ exact => absurd
      (locatedSatisfiesWord (\action => isLifecycleAction action = True) (Refl :: Refl :: Refl :: Refl :: [])
        (MkLocatedActionOccurrence (actionBeforeState birth) (actionAfterState birth) between
          (locatedTransition birth) (afterActionOccurrence birth) (locatedAction birth) exact))

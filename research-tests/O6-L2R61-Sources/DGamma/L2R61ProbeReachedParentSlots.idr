module DGamma.L2R61ProbeReachedParentSlots

import Data.DPair
import Data.List
import Decidable.Equality
import DGamma.Core
import DGamma.Unified
import DGamma.Coeffects
import DGamma.Calculus
import DGamma.Metatheory
import DGamma.L2R10OrdinalData
import DGamma.L2R27Program
import DGamma.L2R60PublisherStageRead
import DGamma.L2R61ReachedParentSlots
import DGamma.L2R61ParentPublisherProbePair
import DGamma.L2R61PublisherAcrossNativeRegistration

%default total
%unbound_implicits off

||| Use two distinct independently observed native registration stages.
||| The selected publisher's inverse is compared only after the actual
||| observed Parent0 forward/captured-inverse composition is run.
export
0 probeReachedParentSlots : {first, last : SystemState Nat Bool (\_ => Unit) Unit String} ->
  {trace : Transitions first last} -> ReachedParentSlots trace ->
  PublisherStageRead trace 5 False -> PublisherStageRead trace 4 True -> ParentPublisherProbePair trace
probeReachedParentSlots slots five four = MkParentPublisherProbePair five four (parentSecondStage slots) (parentFinalStage slots)
  (publisherAcrossNativeRegistration five fiveNotParent (parentSecondStage slots) [registeredStep 2] (parentSecondReads slots))
  (publisherAcrossNativeRegistration four fourNotParent (parentFinalStage slots) [] (parentFinalReads slots))
  where
    0 fiveNotParent : Not (the Nat 5 = 0)
    fiveNotParent Refl impossible

    0 fourNotParent : Not (the Nat 4 = 0)
    fourNotParent Refl impossible

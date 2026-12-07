module DGamma.CP5O19SanctionedOpeningGuardSpike

import DGamma.Core
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP3
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5ImmutableBirthMetadataSpike
import DGamma.CP5UniqueRawNameInsertions
import DGamma.CP5O19CartesianLengthSpike
import DGamma.CP5O19SurfaceSpike
import DGamma.CP5O20BeginObservationSpike
import DGamma.CP5RankedEarlyApplicabilitySpike
import Data.List
import Data.Maybe
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

||| Native location, including its nonempty edge, gives a strict bound in
||| the exact containing trace. No word search or global index oracle.
export
0 o19LocatedOrdinalBound :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, last : SystemState name key value world error} ->
  {trace : Transitions first last} -> {action : Action name key value world error} ->
  (location : LocatedActionOccurrence action trace) -> LT (locatedActionOrdinal location) (transitionCount trace)
o19LocatedOrdinalBound (MkLocatedActionOccurrence before afterState prefixTrace step tail exact split) =
  rewrite sym split in
    rewrite o19TransitionCountAppend prefixTrace (MoreTransitions step tail) in
      replace {p = LTE (S (transitionCount prefixTrace))}
        (plusSuccRightSucc (transitionCount prefixTrace) (transitionCount tail))
        (LTESucc (lteAddRight (transitionCount prefixTrace)))

module DGamma.R269IdentifyPhysicalImage

import Control.Relation
import Data.Nat
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5O19CartesianLengthSpike
import DGamma.CP5O19OrdinalPlanSpike
import DGamma.CP5O19PhysicalOriginSpike
import DGamma.CP5O19SanctionedOpeningGuardSpike

%default total
%unbound_implicits off

||| Identify the already mapped hit by ordinal injectivity. This needs
||| only a physical selection at the predicted slot, not a label search.
public export
0 r269IdentifyPhysicalImage :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} -> {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {initial, sourceEnd, targetEnd : SystemState name key value world error} ->
  {source : Transitions initial sourceEnd} -> {target : Transitions initial targetEnd} ->
  (chain : FiniteAdjacentSwapDerivation name key world error value protocol nameEq keyEq source target) ->
  {request : Action name key value world error} -> (hit : LocatedActionOccurrence request target) ->
  (image, origin : Nat) -> LTE image origin ->
  locatedActionOrdinal (replayActionOrigin (finiteDerivationOccurrenceCorrespondence chain) hit) = origin ->
  ((candidate : O19OccurrenceAt name key world error value target image) ->
    locatedActionOrdinal (replayActionOrigin (finiteDerivationOccurrenceCorrespondence chain) (atLocation candidate)) = origin) ->
  locatedActionOrdinal hit = image
r269IdentifyPhysicalImage {source} {target} chain hit image origin bounded exact verify =
  inspect (o19SelectOrdinal target image (replace {p = LT image} (sym (o19FiniteTraceCount chain))
    (transitive (LTESucc bounded) (replace {p = \at => LT at (transitionCount source)} exact
      (o19LocatedOrdinalBound (replayActionOrigin (finiteDerivationOccurrenceCorrespondence chain) hit))))))
  where
    0 inspect : (candidate : O19OccurrenceAt name key world error value target image) -> locatedActionOrdinal hit = image
    inspect candidate = trans (o19FiniteOrdinalInjective chain hit (atLocation candidate)
      (trans exact (sym (verify candidate)))) (atOrdinal candidate)

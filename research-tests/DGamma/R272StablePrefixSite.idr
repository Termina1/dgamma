module DGamma.R272StablePrefixSite

import Data.Nat
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5O19CartesianLengthSpike
import DGamma.CP5O19PhysicalOriginSpike
import DGamma.CP5O19SanctionedOpeningGuardSpike
import DGamma.R239PhysicalTail
import DGamma.R260SameMeasuredLabels
import DGamma.R269Sweep
import DGamma.R269SweepPrefixOrigin

%default total
%unbound_implicits off

||| Read the identical physical slot on the terminal tape, strictly
||| before the actual admitted sweep. Reselect by ordinal, not by label.
public export
0 r272StablePrefixSite : {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} -> {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {initial, sourceEnd, targetEnd : SystemState name key value world error} ->
  {source : Transitions initial sourceEnd} -> {target : Transitions initial targetEnd} ->
  {chain : FiniteAdjacentSwapDerivation name key world error value protocol nameEq keyEq source target} ->
  {lo, hi, at : Nat} -> R269Sweep lo hi chain -> {request : Action name key value world error} -> {tag : RuleTag} ->
  LT at lo -> R239MeasuredSite request tag at source -> R239MeasuredSite request tag at target
r272StablePrefixSite {name} {key} {world} {error} {value} {source} {target} {chain} {at}
    swept {request} {tag} before site = read (o19SelectOrdinal target at
  (replace {p = LT at} (sym (o19FiniteTraceCount chain))
    (replace {p = \index => LT index (transitionCount source)}
      (actualOrdinal site) (o19LocatedOrdinalBound (actualOccurrence site)))))
  where
    0 read : O19OccurrenceAt name key world error value target at -> R239MeasuredSite request tag at target
    read observed = select (MkR239MeasuredSite (atLocation observed) (atOrdinal observed) Refl)
      where
        0 select : R239MeasuredSite (atAction observed) (transitionTag (locatedTransition (atLocation observed))) at target ->
          R239MeasuredSite request tag at target
        select hit = case r260SameMeasuredLabels source (origin hit) site of
          (action, rule) => replace {p = \label => R239MeasuredSite label tag at target} action
            (replace {p = \nativeTag => R239MeasuredSite (atAction observed) nativeTag at target} rule hit)
          where
            0 origin : (found : R239MeasuredSite (atAction observed)
              (transitionTag (locatedTransition (atLocation observed))) at target) ->
              R239MeasuredSite (atAction observed) (transitionTag (locatedTransition (atLocation observed))) at source
            origin found = MkR239MeasuredSite
              (replayActionOrigin (finiteDerivationOccurrenceCorrespondence chain) (actualOccurrence found))
              (trans (r269SweepPrefixOrigin swept (actualOccurrence found)
                (replace {p = \index => LT index lo} (sym (actualOrdinal found)) before)) (actualOrdinal found))
              (trans (replayActionTagPreserved (finiteDerivationOccurrenceCorrespondence chain) (actualOccurrence found))
                (actualRule found))

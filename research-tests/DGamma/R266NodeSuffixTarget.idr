module DGamma.R266NodeSuffixTarget

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5O19CartesianLengthSpike
import DGamma.CP5O19PhysicalOriginSpike
import DGamma.CP5O19SanctionedOpeningGuardSpike
import DGamma.R239PhysicalTail
import DGamma.R260SameMeasuredLabels
import DGamma.R266NodeSuffixOrigin
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

||| On the actual returned tape, reselect the unchanged physical slot.
||| Its labels are justified by the sealed backward map, not a search.
public export
0 r266NodeSuffixTarget :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} -> {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {initial, first, middle, last, final : SystemState name key value world error} ->
  {source : Transitions initial final} -> {front : Transitions initial first} ->
  {left : Transition first middle} -> {right : Transition middle last} -> {rest : Transitions last final} ->
  {diamond : LocalRelationalDiamond name key world error value nameEq keyEq left right} ->
  (node : AdjacentSwapResult name key world error value protocol nameEq keyEq source front left right rest diamond) ->
  {request : Action name key value world error} -> {tag : RuleTag} -> {at : Nat} ->
  LTE (S (S (transitionCount front))) at -> R239MeasuredSite request tag at source ->
  R239MeasuredSite request tag at (swappedTrace node)
r266NodeSuffixTarget {name} {key} {world} {error} {source} {front} {left} {right} {rest} {diamond} node
    {request} {tag} {at} past site = read (o19SelectOrdinal (swappedTrace node) at
  (replace {p = LT at} (sym (o19AdjacentResultCount source front left right rest diamond node))
    (replace {p = \index => LT index (transitionCount source)}
      (actualOrdinal site) (o19LocatedOrdinalBound (actualOccurrence site)))))
  where
    0 read : O19OccurrenceAt name key world error value (swappedTrace node) at ->
      R239MeasuredSite request tag at (swappedTrace node)
    read observed = choose (MkR239MeasuredSite (atLocation observed) (atOrdinal observed) Refl)
      where
        0 choose : (hit : R239MeasuredSite (atAction observed) (transitionTag (locatedTransition (atLocation observed))) at
          (swappedTrace node)) -> R239MeasuredSite request tag at (swappedTrace node)
        choose hit = case r260SameMeasuredLabels source (r266NodeSuffixOrigin node past hit) site of
          (action, rule) => replace {p = \label => R239MeasuredSite label tag at (swappedTrace node)} action
            (replace {p = \nativeTag => R239MeasuredSite (atAction observed) nativeTag at (swappedTrace node)} rule hit)

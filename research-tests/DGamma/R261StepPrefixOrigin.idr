module DGamma.R261StepPrefixOrigin

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5O19CartesianCursorSpike
import DGamma.R239PhysicalTail
import DGamma.R243NodePhysicalOrigin
import DGamma.R258RootCursor
import DGamma.R259RootCrossing
import DGamma.R259StepAdvance
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

||| Strictly before the pair, the operational occurrence seal identifies
||| the exact fixed origin. Its tag certificate comes from the same seal.
public export
0 r261StepPrefixOrigin : {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} -> {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {initial, final : SystemState name key value world error} -> {source : Transitions initial final} ->
  {root : name} -> {component : Component key value world error} -> {origin, position : Nat} ->
  (old : R258RootCursor name key world error value protocol nameEq keyEq source root component origin position) ->
  (step : R259StepAdvance old) -> {request : Action name key value world error} -> {tag : RuleTag} -> {at : Nat} ->
  LT at position -> R239MeasuredSite request tag at (cursorTrace (rootCursor (nextRoot step))) ->
  R239MeasuredSite request tag at (cursorTrace (rootCursor old))
r261StepPrefixOrigin old step {request} {tag} {at} earlier site =
  pull (replace {p = \cap => R239MeasuredSite request tag at (DPair.snd cap)} (nextTapeExact step) site)
  where
    0 pull : R239MeasuredSite request tag at (swappedTrace (adjacentResult (crossed step))) ->
      R239MeasuredSite request tag at (cursorTrace (rootCursor old))
    pull native = MkR239MeasuredSite
      (replayActionOrigin (swappedOccurrenceCorrespondence (adjacentResult (crossed step))) (actualOccurrence native))
      (r243NodePhysicalOrigin (adjacentResult (crossed step)) (actualOccurrence native) at at (actualOrdinal native)
        (AdjacentPrefixOrdinal (replace {p = LT at} (sym (actualOrdinal (rootSite old))) earlier)))
      (trans (replayActionTagPreserved (swappedOccurrenceCorrespondence (adjacentResult (crossed step))) (actualOccurrence native))
        (actualRule native))

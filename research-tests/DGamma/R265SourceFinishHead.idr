module DGamma.R265SourceFinishHead

import DGamma.Calculus
import DGamma.CP3
import DGamma.Metatheory
import DGamma.R261AdvancePrefix
import DGamma.R263SourceBodyCut
import DGamma.R263SplitSourceBody
import DGamma.R264AttachedCut
import DGamma.R264SourceFinish
import DGamma.R265InspectInteriorHead
import DGamma.R265SourceNeighbor
import Data.List
import Decidable.Equality

%default total
%unbound_implicits off

||| Only the attached strict-interior case asks for the first residual
||| core head. Nothing is not an exclusion about bare residual cores.
public export
0 r265SourceFinishHead : {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {owner : name} ->
  {first, final, end : SystemState name key value world error} -> {body : Transitions first final} ->
  {word : List (Action name key value world error, RuleTag)} -> {cut : R263SourceBodyCut body word} ->
  R264SourceFinish nameEq keyEq owner cut ->
  (leading : R261AdvancePrefix owner body word) -> cut = r263SplitSourceBody leading ->
  AlignedTransitions name key world error value nameEq keyEq body ->
  (outside : Transitions final end) -> Maybe (R265SourceNeighbor nameEq keyEq owner cut outside)
r265SourceFinishHead (R264BareSourceFinish _) _ _ _ _ = Nothing
r265SourceFinishHead (R264AttachedSourceFinish _ _ _ _ (R264CoincidentBoundary _ _ _) _) _ _ _ _ = Nothing
r265SourceFinishHead (R264AttachedSourceFinish _ _ _ _ (R264StrictInterior inside) _) leading exact aligned outside =
  Just (r265InspectInteriorHead inside leading exact aligned outside)

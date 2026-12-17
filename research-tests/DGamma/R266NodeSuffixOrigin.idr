module DGamma.R266NodeSuffixOrigin

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5O19PhysicalOriginSpike
import DGamma.R239PhysicalTail
import DGamma.R243NodePhysicalOrigin
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

||| Read back through one native node, past both transposed cells. The
||| argument is the seal itself, so this applies to either orientation.
public export
0 r266NodeSuffixOrigin :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} -> {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {initial, first, middle, last, final : SystemState name key value world error} ->
  {source : Transitions initial final} -> {front : Transitions initial first} ->
  {left : Transition first middle} -> {right : Transition middle last} -> {rest : Transitions last final} ->
  {diamond : LocalRelationalDiamond name key world error value nameEq keyEq left right} ->
  (node : AdjacentSwapResult name key world error value protocol nameEq keyEq source front left right rest diamond) ->
  {request : Action name key value world error} -> {tag : RuleTag} -> {at : Nat} ->
  LTE (S (S (transitionCount front))) at -> R239MeasuredSite request tag at (swappedTrace node) ->
  R239MeasuredSite request tag at source
r266NodeSuffixOrigin node {at} past site = MkR239MeasuredSite
  (replayActionOrigin (swappedOccurrenceCorrespondence node) (actualOccurrence site))
  (r243NodePhysicalOrigin node (actualOccurrence site) at at (actualOrdinal site) (AdjacentSuffixOrdinal past))
  (trans (replayActionTagPreserved (swappedOccurrenceCorrespondence node) (actualOccurrence site)) (actualRule site))

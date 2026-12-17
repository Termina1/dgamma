module DGamma.R258MovedRootOrigin

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.R239PhysicalTail
import DGamma.R243NodePhysicalOrigin
import Decidable.Equality

%default total
%unbound_implicits off

||| The result's sealed native origin takes the right cell to the original
||| left position. The result is not inferred by comparing root names.
public export
0 r258MovedRootOrigin :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} -> {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {initial, first, middle, last, final : SystemState name key value world error} ->
  {source : Transitions initial final} -> {front : Transitions initial first} ->
  {left : Transition first middle} -> {right : Transition middle last} -> {suffix : Transitions last final} ->
  {diamond : LocalRelationalDiamond name key world error value nameEq keyEq left right} ->
  (node : AdjacentSwapResult name key world error value protocol nameEq keyEq source front left right suffix diamond) ->
  {root : name} -> {component : Component key value world error} ->
  (site : R239MeasuredSite (OInsert root Root component) OInsertTag (S (transitionCount front)) (swappedTrace node)) ->
  locatedActionOrdinal (replayActionOrigin (swappedOccurrenceCorrespondence node) (actualOccurrence site)) = transitionCount front
r258MovedRootOrigin {front} node site = r243NodePhysicalOrigin node (actualOccurrence site)
  (S (transitionCount front)) (transitionCount front) (actualOrdinal site) AdjacentMovedLeftOrdinal

module DGamma.R258SecondMovedRootSite

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5O19SurfaceSpike
import DGamma.R239PhysicalTail
import DGamma.R258MovedRootSite
import Decidable.Equality

%default total
%unbound_implicits off

||| Measure the moved root again using the second node's exact prefix,
||| which consists of the retained source prefix and the actual moved Begin.
public export
0 r258SecondMovedRootSite :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} -> {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {initial, first, middle, last, sourceEnd : SystemState name key value world error} ->
  {source : Transitions initial sourceEnd} -> (front : Transitions initial first) ->
  {left : Transition first middle} -> {right : Transition middle last} -> {suffix : Transitions last sourceEnd} ->
  (d1 : LocalRelationalDiamond name key world error value nameEq keyEq left right) ->
  (n1 : AdjacentSwapResult name key world error value protocol nameEq keyEq source front left right suffix d1) ->
  {next : SystemState name key value world error} ->
  {headEdge : Transition (swappedFinal d1) next} -> {rest : Transitions next (replayedFinal n1)} ->
  (d2 : LocalRelationalDiamond name key world error value nameEq keyEq (movedLeft d1) headEdge) ->
  (n2 : AdjacentSwapResult name key world error value protocol nameEq keyEq (swappedTrace n1)
    (appendTransitions front (MoreTransitions (movedRight d1) NoTransitions)) (movedLeft d1) headEdge rest d2) ->
  {root : name} -> {component : Component key value world error} ->
  transitionAction left = OInsert root Root component -> transitionTag left = OInsertTag ->
  R239MeasuredSite (OInsert root Root component) OInsertTag (S (S (transitionCount front))) (swappedTrace n2)
r258SecondMovedRootSite front d1 n1 d2 n2 {root} {component} labelled tagged =
  replace {p = \pos => R239MeasuredSite (OInsert root Root component) OInsertTag pos (swappedTrace n2)}
    (cong S (transitionPrefixLength front (movedRight d1)))
    (r258MovedRootSite (appendTransitions front (MoreTransitions (movedRight d1) NoTransitions)) d2 n2
      (trans (movedLeftAction d1) labelled) (trans (movedLeftTag d1) tagged))

module DGamma.R258MovedRootSite

import DGamma.Calculus
import DGamma.CP3
import DGamma.Metatheory
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5O19SurfaceSpike
import DGamma.R239PhysicalTail
import DGamma.R240ActualOutcome
import Decidable.Equality

%default total
%unbound_implicits off

||| Read the root moved right by this specific producer result. The
||| split includes its own replayed suffix and its own moved lifecycle cell.
public export
0 r258MovedRootSite :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} -> {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {initial, first, middle, last, final : SystemState name key value world error} ->
  {source : Transitions initial final} -> (front : Transitions initial first) ->
  {left : Transition first middle} -> {right : Transition middle last} -> {suffix : Transitions last final} ->
  (diamond : LocalRelationalDiamond name key world error value nameEq keyEq left right) ->
  (node : AdjacentSwapResult name key world error value protocol nameEq keyEq source front left right suffix diamond) ->
  {root : name} -> {component : Component key value world error} ->
  transitionAction left = OInsert root Root component -> transitionTag left = OInsertTag ->
  R239MeasuredSite (OInsert root Root component) OInsertTag (S (transitionCount front)) (swappedTrace node)
r258MovedRootSite front diamond node labelled tagged =
  r240MeasureLabelled (swappedTrace node) (appendTransitions front (MoreTransitions (movedRight diamond) NoTransitions))
    (movedLeft diamond) (replayedSuffix node)
    (trans (appendTransitionsAssociative front (MoreTransitions (movedRight diamond) NoTransitions)
      (MoreTransitions (movedLeft diamond) (replayedSuffix node))) (sym (swappedDecomposition node)))
    (trans (movedLeftAction diamond) labelled) (trans (movedLeftTag diamond) tagged)
    (transitionPrefixLength front (movedRight diamond))

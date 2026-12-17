module DGamma.R258MovedRootPlacementBlocked

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.R240RootActivationPair
import DGamma.R258AlignedRootGuards
import DGamma.R258LaterRootPlacementBlocked
import Decidable.Equality

%default total
%unbound_implicits off

||| The original adjacent root certifies declaration freedom before the
||| crossed cell. The actual moved root certifies it after that cell. If
||| the crossed cell is internal, the reached root is late.
public export
0 r258MovedRootPlacementBlocked :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} -> {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {initial, first, middle, last, sourceEnd, referenceEnd : SystemState name key value world error} ->
  {reference : Transitions initial referenceEnd} -> {support : SystemState name key value world error} -> {order : List name} ->
  (source : Transitions initial sourceEnd) -> (front : Transitions initial first) ->
  (left : Transition first middle) -> (right : Transition middle last) -> (later : Transitions last sourceEnd) ->
  (d : LocalRelationalDiamond name key world error value nameEq keyEq left right) ->
  (node : AdjacentSwapResult name key world error value protocol nameEq keyEq source front left right later d) ->
  ReplayInvariantBundle name key world error value protocol nameEq keyEq source ->
  {root : name} -> {component : Component key value world error} ->
  transitionAction left = OInsert root Root component ->
  rootInputAtSource name key world error value nameEq (transitionAction right) first = False ->
  Not (CanonicalInputPlacement name key world error value nameEq keyEq support order reference (swappedTrace node))
r258MovedRootPlacementBlocked {name} {key} {world} {error} {value} {nameEq} {keyEq} {first}
    source front left right later d node premises {root} {component} label internal =
  r258LaterRootPlacementBlocked nameEq keyEq root component (swappedTrace node) front (movedRight d) (movedLeft d)
    (replayedSuffix node) (sym (swappedDecomposition node)) (trans (movedLeftAction d) label)
    (trans (cong (\action => rootInputAtSource name key world error value nameEq action first) (movedRightAction d)) internal)
    (snd (r258AlignedRootGuards nameEq keyEq root component first left (MoreTransitions right NoTransitions)
      (r240PairAligned source front left right later (originalDecomposition node) premises) label))
    (snd (r258AlignedRootGuards nameEq keyEq root component (swappedMiddle d) (movedLeft d) NoTransitions
      (snd (alignedAppendSplit (MoreTransitions (movedRight d) NoTransitions) (MoreTransitions (movedLeft d) NoTransitions)
        (movedPairAligned d))) (trans (movedLeftAction d) label)))

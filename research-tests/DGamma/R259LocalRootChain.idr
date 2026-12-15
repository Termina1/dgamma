module DGamma.R259LocalRootChain

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.R259RootCrossing
import Decidable.Equality

%default total
%unbound_implicits off

public export
0 r259LocalRootChain : {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} -> {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {initial, first, middle, last, final : SystemState name key value world error} ->
  (source : Transitions initial final) -> (front : Transitions initial first) ->
  (left : Transition first middle) -> (right : Transition middle last) -> (rest : Transitions last final) ->
  {root : name} -> {component : Component key value world error} -> transitionAction left = OInsert root Root component ->
  (node : R259RootCrossing name key world error value protocol nameEq keyEq source front left right rest root) ->
  FiniteAdjacentSwapDerivation name key world error value protocol nameEq keyEq source (swappedTrace (adjacentResult node))
r259LocalRootChain source front left right rest label node = FiniteAdjacentSwapStep source front left right rest
  (AdjacentOrchestrationActivation left right (PaperInsertStep label) (adjacentActivation node))
  (adjacentDiamond node) (adjacentResult node) (swappedTrace (adjacentResult node)) FiniteAdjacentSwapDone

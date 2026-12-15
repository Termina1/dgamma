module DGamma.R259ConsumeRootAttempt

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.R259RootAttempt
import DGamma.R259RootCrossing
import DGamma.R259PairRefusal
import Decidable.Equality

%default total
%unbound_implicits off

public export
0 r259ConsumeRootAttempt : {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} -> {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {initial, first, middle, final : SystemState name key value world error} ->
  {source : Transitions initial final} -> {front : Transitions initial first} -> {left : Transition first middle} ->
  {root : name} -> {suffix : Transitions middle final} -> {answer : Type} ->
  R259RootAttempt protocol nameEq keyEq source front left root suffix ->
  ((0 empty : transitionCount suffix = 0) -> answer) ->
  ({last : SystemState name key value world error} -> (right : Transition middle last) -> (rest : Transitions last final) ->
    (0 headExact : MoreTransitions right rest = suffix) ->
    Either (R259PairRefusal nameEq keyEq first root right)
      (R259RootCrossing name key world error value protocol nameEq keyEq source front left right rest root) -> answer) ->
  answer
r259ConsumeRootAttempt R259NeighborUnavailable empty pair = empty Refl
r259ConsumeRootAttempt (R259AdjacentAttempt right rest observed) empty pair = pair right rest Refl observed

module DGamma.R259RootAttempt

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.R259RootCrossing
import DGamma.R259PairRefusal
import Decidable.Equality

%default total
%unbound_implicits off

||| There is deliberately no substitute neighbor supplied by an episode or
||| prefix label. The right edge, if any, must be the head of this suffix.
public export
data R259RootAttempt : {name, key, world, error : Type} -> {value : key -> Type} ->
  (protocol : RegistrationProtocol key value world error) -> (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  {initial, first, middle, final : SystemState name key value world error} ->
  (source : Transitions initial final) -> (front : Transitions initial first) -> (left : Transition first middle) ->
  (root : name) -> Transitions middle final -> Type where
  R259NeighborUnavailable : {name, key, world, error : Type} -> {value : key -> Type} ->
    {protocol : RegistrationProtocol key value world error} -> {nameEq : DecEq name} -> {keyEq : DecEq key} ->
    {initial, first, middle : SystemState name key value world error} -> {source : Transitions initial middle} ->
    {front : Transitions initial first} -> {left : Transition first middle} -> {root : name} ->
    R259RootAttempt protocol nameEq keyEq source front left root NoTransitions
  R259AdjacentAttempt : {name, key, world, error : Type} -> {value : key -> Type} ->
    {protocol : RegistrationProtocol key value world error} -> {nameEq : DecEq name} -> {keyEq : DecEq key} ->
    {initial, first, middle, last, final : SystemState name key value world error} -> {source : Transitions initial final} ->
    {front : Transitions initial first} -> {left : Transition first middle} -> {root : name} ->
    (right : Transition middle last) -> (rest : Transitions last final) ->
    Either (R259PairRefusal nameEq keyEq first root right)
      (R259RootCrossing name key world error value protocol nameEq keyEq source front left right rest root) ->
    R259RootAttempt protocol nameEq keyEq source front left root (MoreTransitions right rest)

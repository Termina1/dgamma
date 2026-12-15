module DGamma.R259TryPair

import DGamma.Calculus
import DGamma.CP3
import DGamma.Metatheory
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.R259ActivationKind
import DGamma.R259NeighborView
import DGamma.R259InspectNeighbor
import DGamma.R259EarlyView
import DGamma.R259ObserveEarly
import DGamma.R259RootCrossing
import DGamma.R259ProduceRootCrossing
import DGamma.R259PairRefusal
import Decidable.Equality

%default total
%unbound_implicits off

public export
0 r259TryPair : {name, key, world, error : Type} -> {value : key -> Type} ->
  (protocol : RegistrationProtocol key value world error) -> (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  {initial, last, final : SystemState name key value world error} ->
  (source : Transitions initial final) -> (first, middle : SystemState name key value world error) ->
  (front : Transitions initial first) -> (left : Transition first middle) ->
  (right : Transition middle last) -> (rest : Transitions last final) ->
  appendTransitions front (MoreTransitions left (MoreTransitions right rest)) = source ->
  ReplayInvariantBundle name key world error value protocol nameEq keyEq source ->
  (root : name) -> (component : Component key value world error) -> transitionAction left = OInsert root Root component ->
  Either (R259PairRefusal nameEq keyEq first root right)
    (R259RootCrossing name key world error value protocol nameEq keyEq source front left right rest root)
r259TryPair {name} {key} {world} {error} {value} protocol nameEq keyEq
    source first middle front left right rest split bundle root component label =
  case r259InspectNeighbor nameEq middle right of
    R259ExternalNeighbor external => Left (R259PairExternal external)
    R259UnsupportedNeighbor internal unsupported => Left (R259PairUnsupported internal unsupported)
    R259ActivationNeighbor kind => case decEq @{nameEq} (transitionActor right) root of
      Yes collision => Left (R259PairCollision kind collision)
      No distinct => case r259ObserveEarly nameEq keyEq first (transitionAction right) (transitionTag right) of
        R259EarlyMissing absent => Left (R259PairMissing kind distinct absent)
        R259EarlyChanged actual end changed different => Left (R259PairChanged kind distinct actual end changed different)
        R259EarlyAgrees end checked => Right
          (r259ProduceRootCrossing protocol nameEq keyEq source front left right rest split bundle root component label kind distinct end checked)

module DGamma.R259TryRootSite

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.R239PhysicalTail
import DGamma.R259RootAttempt
import DGamma.R259TryPair
import Decidable.Equality

%default total
%unbound_implicits off

public export
0 r259TryRootSite : {name, key, world, error : Type} -> {value : key -> Type} ->
  (protocol : RegistrationProtocol key value world error) -> (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  {initial, final : SystemState name key value world error} ->
  (source : Transitions initial final) -> ReplayInvariantBundle name key world error value protocol nameEq keyEq source ->
  (root : name) -> (component : Component key value world error) -> {position : Nat} ->
  (site : R239MeasuredSite (OInsert root Root component) OInsertTag position source) ->
  R259RootAttempt protocol nameEq keyEq source (beforeActionOccurrence (actualOccurrence site))
    (locatedTransition (actualOccurrence site)) root (afterActionOccurrence (actualOccurrence site))
r259TryRootSite {name} {key} {world} {error} {value} protocol nameEq keyEq source bundle root component site =
  observe source bundle (actionBeforeState (actualOccurrence site)) (actionAfterState (actualOccurrence site))
    (beforeActionOccurrence (actualOccurrence site)) (locatedTransition (actualOccurrence site))
    (afterActionOccurrence (actualOccurrence site)) (actionOccurrenceDecomposition (actualOccurrence site))
    (locatedAction (actualOccurrence site))
  where
    0 observe : {start, end : SystemState name key value world error} ->
      (whole : Transitions start end) -> ReplayInvariantBundle name key world error value protocol nameEq keyEq whole ->
      (before, afterRoot : SystemState name key value world error) ->
      (front : Transitions start before) -> (insert : Transition before afterRoot) -> (suffix : Transitions afterRoot end) ->
      appendTransitions front (MoreTransitions insert suffix) = whole ->
      transitionAction insert = OInsert root Root component ->
      R259RootAttempt protocol nameEq keyEq whole front insert root suffix
    observe whole capital before afterRoot front insert NoTransitions split label = R259NeighborUnavailable
    observe whole capital before afterRoot front insert (MoreTransitions edge rest) split label = R259AdjacentAttempt edge rest
      (r259TryPair protocol nameEq keyEq whole before afterRoot front insert edge rest split capital root component label)

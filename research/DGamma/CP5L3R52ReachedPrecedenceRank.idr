module DGamma.CP5L3R52ReachedPrecedenceRank

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP4Support
import DGamma.CP4SupportSolution
import DGamma.Metatheory
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

||| Strict descent for an actual endpoint dependency edge of a reached,
||| disciplined original. Ranks are obtained from insertion provenance.
public export
0 l3r52ReachedPrecedenceRank :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (protocol : RegistrationProtocol key value world error) ->
  {state : SystemState name key value world error} ->
  (reached : ReachedFromEmpty name key world error value nameEq keyEq state) ->
  RegistrationDiscipline protocol nameEq (reachTrace reached) ->
  {provider, consumer : name} -> (edge : PrecedenceEdge nameEq provider consumer state) ->
  (lower : Nat ** upper : Nat **
    ( registrationRank protocol (fiberComponent (providerFiber edge)) = Just lower,
      registrationRank protocol (fiberComponent (consumerFiber edge)) = Just upper,
      LT lower upper ))
l3r52ReachedPrecedenceRank nameEq keyEq protocol {state} reached discipline {provider} {consumer}
    (MkPrecedenceEdge wanted supplied receiving foundP foundC provides depends) =
  consume (reachedRegistryProtocolRanked protocol nameEq keyEq reached
    (registrationDisciplineProvenance protocol nameEq (reachTrace reached) discipline))
  where
    0 consume : RegistryProtocolRanked protocol nameEq state ->
      (lower : Nat ** upper : Nat **
        ( registrationRank protocol (fiberComponent supplied) = Just lower,
          registrationRank protocol (fiberComponent receiving) = Just upper,
          LT lower upper ))
    consume ranked = case (ranked provider supplied foundP, ranked consumer receiving foundC) of
      ((lower ** rankedP), (upper ** rankedC)) =>
        (lower ** upper ** (rankedP, rankedC,
          precedenceRankIncreases protocol (fiberComponent supplied) (fiberComponent receiving)
            lower upper rankedP rankedC wanted provides depends))

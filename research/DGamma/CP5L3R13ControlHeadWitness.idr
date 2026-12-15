module DGamma.CP5L3R13ControlHeadWitness

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5GeneratedOrchestrationMatched
import Decidable.Equality

%default total
%unbound_implicits off

||| Evidence for a roster row without yet choosing a prefix or a suffix.
public export
data L3R13ControlHeadWitness :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) ->
  (site : Nat) -> (live : GenerationEnvironment name) ->
  (source : SystemState name key value world error) ->
  Action name key value world error -> (Nat, Bool, RegistrationGeneration name) -> Type where
  L3R13ControlObserved :
    {name, key, world, error : Type} -> {value : key -> Type} ->
    {nameEq : DecEq name} -> {site : Nat} -> {live : GenerationEnvironment name} ->
    {source : SystemState name key value world error} ->
    (actor : name) -> (removal : Bool) -> (fiber : Fiber name key value world error) -> (parent : name) ->
    (stamp : RegistrationGeneration name) ->
    (0 found : lookupFiber {name} {key} {world} {error} {value} @{nameEq} actor (registry source) = Just fiber) ->
    (0 child : fiberParent fiber = ChildOf parent) ->
    (0 current : lookupCurrentGeneration @{nameEq} actor live = Just stamp) ->
    L3R13ControlHeadWitness nameEq site live source
      (generatedOrchestrationAction name key world error value removal actor) (site, removal, stamp)

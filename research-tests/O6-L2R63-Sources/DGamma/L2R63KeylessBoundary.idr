module DGamma.L2R63KeylessBoundary

import Data.List
import Data.List.Elem
import Data.Maybe
import Decidable.Equality
import DGamma.Coeffects
import DGamma.Calculus
import DGamma.Metatheory
import DGamma.CP3

%default total
%unbound_implicits off

||| CP3 component totality from the acting owner's actual reached row
||| and its empty declared provision list. The component may have a
||| nonempty program and real dependencies.
export
0 keylessBoundary : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> {0 before, after : SystemState name key value world error} ->
  (edge : Transition before after) -> (owner : Fiber name key value world error) ->
  (0 occupied : lookupFiber @{ne} (actionOwner (transitionAction edge)) (registry after) = Just owner) ->
  (0 keyless : dependencies (componentProvisions (fiberComponent owner)) = []) ->
  TransitionComponentTotal ne ke edge
keylessBoundary ne ke edge owner occupied keyless reached actual active wanted member =
  absurd (replace {p = Elem wanted} keyless (replace
    {p = \row => Elem wanted (dependencies (componentProvisions (fiberComponent row)))}
    (justInjective (trans (sym actual) occupied)) member))

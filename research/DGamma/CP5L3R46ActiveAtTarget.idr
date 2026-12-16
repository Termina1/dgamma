module DGamma.CP5L3R46ActiveAtTarget

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R45ClosedLifeAtLookup
import DGamma.CP5L3R45ClosedPhaseTarget
import Data.Maybe
import Decidable.Equality

%default total
%unbound_implicits off

||| Read back R45's local phase bit at a literal original endpoint lookup.
public export
0 l3r46ActiveAtTarget :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  (state : SystemState name key value world error) ->
  quiet @{nameEq} @{keyEq} state = True -> noFailedFibers state = True ->
  (actor : name) -> (cell : Fiber name key value world error) ->
  lookupFiber @{nameEq} actor (registry state) = Just cell ->
  supportedActiveAt @{nameEq} actor state = isJust (targetFiber @{nameEq} @{keyEq} cell (registry state))
l3r46ActiveAtTarget nameEq keyEq state quietEnd noFailure actor cell found =
  rewrite found in l3r45ClosedPhaseTarget (l3r45ClosedLifeAtLookup nameEq keyEq state quietEnd noFailure actor cell found)

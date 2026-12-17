module DGamma.CP5L3R11CrossedInertVestigial

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R7CheckedWord
import DGamma.CP5L3R7ExecuteWord
import DGamma.CP5L3R7FixtureComponents
import DGamma.CP5L3R7FixtureKey
import DGamma.CP5L3R7FixtureReach
import DGamma.CP5L3R7FixtureWord
import DGamma.CP5L3R9CrossedEmptySupport
import DGamma.CP5L3R11CrossedInertGuards
import DGamma.CP5L3R11InertFiberReadback
import Data.List
import Data.List.Elem
import Data.Maybe
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| Build the vestigial row from independent runtime observations and the
||| exact current/deleted membership. Used only for rows 2 (False) and 3 (True).
public export
0 l3r11CrossedInertVestigial : (side, third : Bool) ->
  {currents : GenerationEnvironment Nat} -> {discarded : List (RegistrationGeneration Nat)} ->
  (stamp : RegistrationGeneration Nat) ->
  (0 current : lookupCurrentGeneration @{the (DecEq Nat) %search}
    (if third then 3 else 2) currents = Just stamp) ->
  (0 deleted : Elem stamp discarded) ->
  VestigialEndpointGeneration Nat Void Unit Void (const Unit)
    (the (DecEq Nat) %search) (the (DecEq Void) %search) currents discarded
    (if third then 3 else 2) (DPair.fst (l3r7FixtureReach side))
l3r11CrossedInertVestigial side third stamp current deleted =
  case l3r11CrossedInertGuards side third of
    (shape, noChildren) => case success
      (l3r11InertFiberReadback
        (lookupFiber {name = Nat} {key = Void} {value = const Unit} {world = Unit} {error = Void}
          @{the (DecEq Nat) %search} (if third then 3 else 2) (registry (DPair.fst (l3r7FixtureReach side))))) shape of
      (fiber ** (found, marked, clean, emptyTable)) =>
        MkVestigialEndpointGeneration stamp current deleted fiber found marked clean emptyTable noChildren
          (cong (listMember @{the (DecEq Nat) %search} (if third then 3 else 2)) (l3r9CrossedEmptySupport side))
  where
    0 success : {a : Type} -> (observed : Maybe a) -> (0 readback : isJust observed = True) -> a
    success (Just answer) _ = answer
    success Nothing Refl impossible

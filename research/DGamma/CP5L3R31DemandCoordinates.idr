module DGamma.CP5L3R31DemandCoordinates

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP4DeletionBoundaryPlan
import DGamma.CP5L3R7CheckedWord
import DGamma.CP5L3R7FixtureKey
import DGamma.CP5L3R11WordLiveEnvironment
import DGamma.CP5L3R21DemandComplete
import DGamma.CP5L3R21DemandStamps
import DGamma.CP5L3R21RetainedReach
import DGamma.CP5L3R21RetainedWord
import DGamma.CP5L3R22R21DemandStamp
import DGamma.CP5L3R22R21EventDescriptor
import Data.List.Elem
import Decidable.Equality

%default total
%unbound_implicits off

||| Any live generated demand at either retained endpoint has the exact
||| native child stamp. Roots and absent keys cannot enter this demand.
public export
0 l3r31DemandCoordinates : (side : Bool) -> (actor, site, parent : Nat) ->
  (cell : Fiber Nat Void (const Unit) Unit Void) ->
  (0 current : lookupCurrentGeneration @{the (DecEq Nat) %search} actor
    (l3r11WordLiveEnvironment (the (DecEq Nat) %search) 0 [] (l3r21RetainedWord side)) =
      Just (MkRegistrationGeneration actor site)) ->
  (0 found : lookupFiber @{the (DecEq Nat) %search} actor (registry (DPair.fst (l3r21RetainedReach side))) = Just cell) ->
  (0 generated : fiberParent cell = ChildOf parent) ->
  MkRegistrationGeneration actor site = MkRegistrationGeneration (if side then 2 else 1) (if side then 5 else 3)
l3r31DemandCoordinates side actor site parent cell current found generated =
  trans (l3r22R21DemandStamp side (MkRegistrationGeneration actor site)
    (l3r21DemandComplete (the (DecEq Nat) %search) (registry (DPair.fst (l3r21RetainedReach side)))
      {actor} {parent} {stamp = MkRegistrationGeneration actor site}
      (currentGenerationEntryFromLookup (the (DecEq Nat) %search) actor
        (MkRegistrationGeneration actor site)
        (l3r11WordLiveEnvironment (the (DecEq Nat) %search) 0 [] (l3r21RetainedWord side)) current)
      cell found generated)) (concrete side)
  where
    0 concrete : (order : Bool) -> eventChildGeneration (l3r22R21EventDescriptor order) =
      MkRegistrationGeneration (if order then 2 else 1) (if order then 5 else 3)
    concrete False = Refl
    concrete True = Refl

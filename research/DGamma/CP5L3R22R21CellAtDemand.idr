module DGamma.CP5L3R22R21CellAtDemand

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R7CheckedWord
import DGamma.CP5L3R7FixtureComponents
import DGamma.CP5L3R7FixtureKey
import DGamma.CP5L3R11WordLiveEnvironment
import DGamma.CP5L3R21DemandStamps
import DGamma.CP5L3R21RetainedReach
import DGamma.CP5L3R21RetainedWord
import DGamma.CP5L3R22ActiveCell
import DGamma.CP5L3R22R21DemandedCell
import DGamma.CP5L3R22R21DemandStamp
import DGamma.CP5L3R22R21EventDescriptor
import Data.List.Elem
import Decidable.Equality

%default total
%unbound_implicits off

||| At every independently read resident demand, the actual original endpoint
||| has the literal unretired active child of Root0. Transport uses the name
||| of the exact demanded stamp, not an unrestricted raw-name assertion.
public export
0 l3r22R21CellAtDemand : (side : Bool) -> (stamp : RegistrationGeneration Nat) ->
  Elem stamp (l3r21DemandStamps {name = Nat} {key = Void} {value = const Unit} {world = Unit} {error = Void}
    (the (DecEq Nat) %search) (l3r11WordLiveEnvironment (the (DecEq Nat) %search) Z [] (l3r21RetainedWord side))
    (registry (DPair.fst (l3r21RetainedReach side)))) ->
  L3R22ActiveCell (the (DecEq Nat) %search) (generationName stamp) (l3r7FixtureComponent 3) (ChildOf 0)
    (DPair.fst (l3r21RetainedReach side))
l3r22R21CellAtDemand side stamp demanded =
  replace {p = \actor => L3R22ActiveCell (the (DecEq Nat) %search) actor (l3r7FixtureComponent 3)
    (ChildOf 0) (DPair.fst (l3r21RetainedReach side))}
    (sym (trans (cong generationName (l3r22R21DemandStamp side stamp demanded)) (actorExact side)))
    (l3r22R21DemandedCell side)
  where
    0 actorExact : (order : Bool) -> generationName (eventChildGeneration (l3r22R21EventDescriptor order)) = (if order then 2 else 1)
    actorExact False = Refl
    actorExact True = Refl

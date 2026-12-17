module DGamma.CP5L3R30LeftWordNoRemove

import DGamma.Calculus
import DGamma.CP5L3R7FixtureComponents
import DGamma.CP5L3R7FixtureWord
import Data.List
import Data.List.Elem

%default total
%unbound_implicits off

||| Native left words contain retirements, but no removals at any name.
public export
0 l3r30LeftWordNoRemove : (actor : Nat) ->
  Not (Elem (ORemove actor) (l3r7FixtureWord False))
l3r30LeftWordNoRemove actor member = absent member Refl
  where
    isRemove : Action Nat Void (const Unit) Unit Void -> Bool
    isRemove (ORemove _) = True
    isRemove _ = False

    hasRemove : List (Action Nat Void (const Unit) Unit Void) -> Bool
    hasRemove [] = False
    hasRemove (op :: rest) = isRemove op || hasRemove rest

    0 closeHead : (observed : Bool) -> (later : Bool) ->
      (observed || later) = False -> later = False
    closeHead False _ clear = clear
    closeHead True _ clear = case clear of Refl impossible

    0 absent : {ops : List (Action Nat Void (const Unit) Unit Void)} ->
      Elem (ORemove actor) ops -> hasRemove ops = False -> Void
    absent Here clear = case clear of Refl impossible
    absent {ops = op :: rest} (There later) clear =
      absent later (closeHead (isRemove op) (hasRemove rest) clear)

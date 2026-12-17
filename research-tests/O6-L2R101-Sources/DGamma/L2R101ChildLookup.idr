module DGamma.L2R101ChildLookup

import Data.Maybe
import Decidable.Equality
import DGamma.Calculus
import DGamma.L2R101ChildMark

%default total
%unbound_implicits off

||| Only the Fresh and Retired marks assert a lookup, at this actual source.
public export
0 ChildLookup : DecEq Nat -> Component Bool (\_ => Unit) Unit String ->
  ChildMark -> SystemState Nat Bool (\_ => Unit) Unit String -> Type
ChildLookup ne child UnreadChild source = Unit
ChildLookup ne child FreshChild5 source = lookupFiber @{ne} {name = Nat} {key = Bool} {world = Unit} {error = String}
  {value = \_ => Unit} 5 (registry source) = Just (freshFiber child (ChildOf 2))
ChildLookup ne child RetiredChild5 source = lookupFiber @{ne} {name = Nat} {key = Bool} {world = Unit} {error = String}
  {value = \_ => Unit} 5 (registry source) = Just (retireFiber (freshFiber child (ChildOf 2)))

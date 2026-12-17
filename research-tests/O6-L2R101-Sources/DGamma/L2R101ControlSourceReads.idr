module DGamma.L2R101ControlSourceReads

import Data.DPair
import Data.Maybe
import Decidable.Equality
import DGamma.Calculus
import DGamma.L2R101ChildLookup
import DGamma.L2R101ChildMark

%default total
%unbound_implicits off

||| Report real pre-control lookups, both the resident Child5 and the
||| actual controlling owner. All non-control requests impose no read.
public export
0 ControlSourceReads : DecEq Nat -> Component Bool (\_ => Unit) Unit String ->
  SystemState Nat Bool (\_ => Unit) Unit String -> Action Nat Bool (\_ => Unit) Unit String -> Type
ControlSourceReads ne child source (LBegin owner) =
  (ChildLookup ne child FreshChild5 source, (row : Fiber Nat Bool (\_ => Unit) Unit String **
    lookupFiber @{ne} {name = Nat} {key = Bool} {world = Unit} {error = String} {value = \_ => Unit}
      owner (registry source) = Just row))
ControlSourceReads ne child source (LAdvance owner) =
  (ChildLookup ne child FreshChild5 source, (row : Fiber Nat Bool (\_ => Unit) Unit String **
    lookupFiber @{ne} {name = Nat} {key = Bool} {world = Unit} {error = String} {value = \_ => Unit}
      owner (registry source) = Just row))
ControlSourceReads _ _ _ (OInsert _ _ _) = Unit
ControlSourceReads _ _ _ (ORetire _) = Unit
ControlSourceReads _ _ _ (ORemove _) = Unit
ControlSourceReads _ _ _ (LDivert _) = Unit
ControlSourceReads _ _ _ (LLeave _) = Unit
ControlSourceReads _ _ _ (LUnload _) = Unit

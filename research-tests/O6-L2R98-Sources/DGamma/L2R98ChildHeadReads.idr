module DGamma.L2R98ChildHeadReads

import Data.List
import Data.List.Elem
import Data.Maybe
import Decidable.Equality
import Decidable.Decidable
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP4RuntimeBindings
import DGamma.L2R90ChildRootFrame

%default total
%unbound_implicits off

||| Read Child5 on both actual source states using the next edge's name
||| decision. The ordered frame identifies the first row in both states.
export
0 childHeadReads : (ne : DecEq Nat) -> {root : Nat} ->
  {moving : Component Bool (\_ => Unit) Unit String} ->
  {child : Fiber Nat Bool (\_ => Unit) Unit String} ->
  (old, current : SystemState Nat Bool (\_ => Unit) Unit String) ->
  (0 frame : ChildRootFrame root moving child old current) ->
  (lookupFiber @{ne} {name = Nat} {key = Bool} {world = Unit} {error = String} {value = \_ => Unit}
    5 (registry old) = Just child,
   lookupFiber @{ne} {name = Nat} {key = Bool} {world = Unit} {error = String} {value = \_ => Unit}
    5 (registry current) = Just child)
childHeadReads ne {root} {moving} {child}
    (MkSystemState _ (MkCoeffectContext _ _)) (MkSystemState _ (MkCoeffectContext _ _)) frame =
  (trans (cong read (cong snapshotBindings (oldChildHead frame))) (atHead 5 (childTail frame) (decEq @{ne} 5 5) Refl Refl),
   trans (cong read (cong snapshotBindings (reachedChildHead frame)))
     (atHead 5 (Bind root (freshFiber moving Root) :: childTail frame) (decEq @{ne} 5 5) Refl Refl))
  where
    0 read : List (Binding Nat (FiberAt Nat Bool (\_ => Unit) Unit String)) -> Maybe (Fiber Nat Bool (\_ => Unit) Unit String)
    read = lookupEntries @{ne} {value = FiberAt Nat Bool (\_ => Unit) Unit String} 5

    0 atHead : (head : Nat) -> (rest : List (Binding Nat (FiberAt Nat Bool (\_ => Unit) Unit String))) ->
      (decision : Dec (5 = head)) -> (0 seen : decEq @{ne} 5 head = decision) ->
      (0 same : head = 5) -> read (Bind head child :: rest) = Just child
    atHead _ _ (Yes Refl) seen _ = rewrite seen in Refl
    atHead _ _ (No contra) _ same = void (contra (sym same))

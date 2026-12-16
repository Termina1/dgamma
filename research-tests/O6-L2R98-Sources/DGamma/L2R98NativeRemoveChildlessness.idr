module DGamma.L2R98NativeRemoveChildlessness

import Data.List
import Data.List.Elem
import Data.Maybe
import Decidable.Equality
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP4RuntimeBindings
import DGamma.L2R85CheckedRemoveNoChildren
import DGamma.L2R90ChildRootFrame

%default total
%unbound_implicits off

||| Invert the actual original Remove to obtain childlessness. The added
||| row is a Root, so isChildOf 5 is false at that row regardless of its
||| name, and the same scan over the reached ordered source stays false.
export
0 nativeRemoveChildlessness : (ne : DecEq Nat) -> (ke : DecEq Bool) ->
  {root : Nat} -> {moving : Component Bool (\_ => Unit) Unit String} ->
  {row : Fiber Nat Bool (\_ => Unit) Unit String} ->
  (old, oldAfter, current : SystemState Nat Bool (\_ => Unit) Unit String) ->
  (0 frame : ChildRootFrame root moving row old current) ->
  (0 original : checkedApplyAction @{ne} @{ke} (ORemove 5) old = Just (ORemoveTag, oldAfter)) ->
  (fiberParent (freshFiber {name = Nat} moving Root) = Root,
   hasChild @{ne} {name = Nat} {key = Bool} {world = Unit} {error = String} {value = \_ => Unit} 5 (registry old) = False,
   hasChild @{ne} {name = Nat} {key = Bool} {world = Unit} {error = String} {value = \_ => Unit} 5 (registry current) = False)
nativeRemoveChildlessness ne ke {root} {moving} {row} old oldAfter current frame original =
  (Refl, noneOld, trans (cong scan (cong snapshotBindings (reachedChildHead frame)))
    (trans skipRoot (trans (sym (cong scan (cong snapshotBindings (oldChildHead frame)))) noneOld)))
  where
    0 scan : List (Binding Nat (FiberAt Nat Bool (\_ => Unit) Unit String)) -> Bool
    scan = hasChildIn @{ne} {name = Nat} {key = Bool} {world = Unit} {error = String} {value = \_ => Unit} 5

    0 noneOld : hasChild @{ne} {name = Nat} {key = Bool} {world = Unit} {error = String} {value = \_ => Unit} 5 (registry old) = False
    noneOld = checkedRemoveNoChildren ne ke 5 old oldAfter original

    0 skipRoot : scan (Bind 5 row :: Bind root (freshFiber moving Root) :: childTail frame) = scan (Bind 5 row :: childTail frame)
    skipRoot = Refl

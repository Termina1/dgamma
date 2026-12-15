module DGamma.L2R80TwoInsertRows

import Data.List
import Data.Maybe
import Decidable.Equality
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP4RuntimeBindings
import DGamma.L2R13PacketEndpointTransport
import DGamma.L2R14ActionShapes
import DGamma.L2R15NativeInsertShape

%default total
%unbound_implicits off

||| The physical row order is the reverse of the two checked insertions.
||| This is an ordered list observation, not an equality of the two orders.
export
0 twoInsertRows : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (inner, outer : name) ->
  (innerParent, outerParent : Parent name) -> (innerComp, outerComp : Component key value world error) ->
  (a, b, c : SystemState name key value world error) ->
  (0 first : checkedApplyAction @{ne} @{ke} (OInsert inner innerParent innerComp) a = Just (OInsertTag, b)) ->
  (0 second : checkedApplyAction @{ne} @{ke} (OInsert outer outerParent outerComp) b = Just (OInsertTag, c)) ->
  bindings (registry c) = Bind outer (freshFiber outerComp outerParent) ::
    Bind inner (freshFiber innerComp innerParent) :: bindings (registry a)
twoInsertRows ne ke inner outer innerParent outerParent innerComp outerComp a b c first second = trans
  (cong snapshotBindings (nativeActionShapeSnapshot c second
    (nativeInsertShape ne ke outer outerParent outerComp b c OInsertTag second)))
  (cong (Bind outer (freshFiber outerComp outerParent) ::) (cong snapshotBindings
    (nativeActionShapeSnapshot b first (nativeInsertShape ne ke inner innerParent innerComp a b OInsertTag first))))

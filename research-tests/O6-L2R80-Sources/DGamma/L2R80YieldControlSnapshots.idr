module DGamma.L2R80YieldControlSnapshots

import Data.List
import Data.Maybe
import Decidable.Equality
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP4RuntimeBindings
import DGamma.L2R2SmallStates
import DGamma.L2R10OrdinalData
import DGamma.L2R76Child5RemoveInternal
import DGamma.L2R76NativeChildRemoveSnapshot
import DGamma.L2R77Child5RetireInternal
import DGamma.L2R77NativeChildRetireSnapshot
import DGamma.L2R78Child5RetiredAtNativeEdge
import DGamma.L2R80YieldRemoveLists

%default total
%unbound_implicits off

||| Use both actual Retires and Removes at their own sources. Ordered
||| agreement is reached after Remove, never at the two Retire sources.
export
0 yieldControlSnapshots :
  {a, b, c, d, e, f : SystemState Nat Bool (\_ => Unit) Unit String} ->
  (lr : Transition a b) -> (rr : Transition c d) -> (ld : Transition b e) -> (rd : Transition d f) ->
  (0 lrOp : transitionAction lr = ORetire 5) -> (0 lrTag : transitionTag lr = ORetireTag) ->
  (0 rrOp : transitionAction rr = ORetire 5) -> (0 rrTag : transitionTag rr = ORetireTag) ->
  (0 ldOp : transitionAction ld = ORemove 5) -> (0 rdOp : transitionAction rd = ORemove 5) ->
  (root : Nat) -> (0 distinct : Not (the Nat 5 = root)) -> (comp : Component Bool (\_ => Unit) Unit String) ->
  (base : List (Binding Nat (\_ => Fiber Nat Bool (\_ => Unit) Unit String))) ->
  (0 lrRows : bindings (registry a) = Bind root (freshFiber comp Root) :: Bind 5 (freshFiber (smallComponent False) (ChildOf 2)) :: base) ->
  (0 rrRows : bindings (registry c) = Bind 5 (freshFiber (smallComponent False) (ChildOf 2)) :: Bind root (freshFiber comp Root) :: base) ->
  (0 leftFound : lookupFiber @{fst fixtureDictionaries} 5 (registry a) = Just (freshFiber (smallComponent False) (ChildOf 2))) ->
  (0 rightFound : lookupFiber @{fst fixtureDictionaries} 5 (registry c) = Just (freshFiber (smallComponent False) (ChildOf 2))) ->
  (runtimeSnapshot e = runtimeSnapshot f,
   Not (RootOrchestrationStep (fst fixtureDictionaries) lr), Not (RootOrchestrationStep (fst fixtureDictionaries) rr),
   Not (RootOrchestrationStep (fst fixtureDictionaries) ld), Not (RootOrchestrationStep (fst fixtureDictionaries) rd))
yieldControlSnapshots {e} {f} lr rr ld rd lrOp lrTag rrOp rrTag ldOp rdOp root distinct comp base lrRows rrRows leftFound rightFound =
  case yieldRemoveLists root distinct (freshFiber comp Root) (freshFiber (smallComponent False) (ChildOf 2))
    (retireFiber (freshFiber (smallComponent False) (ChildOf 2))) base of
    (leftAlgebra, rightAlgebra) =>
      (unitSnapshot (runtimeSnapshot e) (runtimeSnapshot f)
        (trans (eraseRows lr ld lrOp ldOp leftFound lrRows leftAlgebra)
          (sym (eraseRows rr rd rrOp rdOp rightFound rrRows rightAlgebra))),
       child5RetireInternal lr lrOp leftFound, child5RetireInternal rr rrOp rightFound,
       child5RemoveInternal ld ldOp (child5RetiredAtNativeEdge lr lrOp lrTag leftFound),
       child5RemoveInternal rd rdOp (child5RetiredAtNativeEdge rr rrOp rrTag rightFound))
  where
    0 unitSnapshot : (x, y : RuntimeSnapshot Nat Bool Unit String (\_ => Unit)) ->
      (0 rows : snapshotBindings x = snapshotBindings y) -> x = y
    unitSnapshot (MkRuntimeSnapshot () _) (MkRuntimeSnapshot () _) rows = cong (MkRuntimeSnapshot ()) rows

    0 eraseRows : {s, t, u : SystemState Nat Bool (\_ => Unit) Unit String} ->
      (r : Transition s t) -> (m : Transition t u) ->
      (0 rOp : transitionAction r = ORetire 5) -> (0 mOp : transitionAction m = ORemove 5) ->
      (0 found : lookupFiber @{fst fixtureDictionaries} 5 (registry s) = Just (freshFiber (smallComponent False) (ChildOf 2))) ->
      {ordered : List (Binding Nat (\_ => Fiber Nat Bool (\_ => Unit) Unit String))} ->
      (0 rows : bindings (registry s) = ordered) ->
      (0 algebra : deleteEntries @{fst fixtureDictionaries} 5 (replaceEntries @{fst fixtureDictionaries} 5
        (retireFiber (freshFiber (smallComponent False) (ChildOf 2))) ordered) = Bind root (freshFiber comp Root) :: base) ->
      bindings (registry u) = Bind root (freshFiber comp Root) :: base
    eraseRows {u} r m rOp mOp found rows algebra = trans (cong snapshotBindings (nativeChildRemoveSnapshot m mOp))
      (trans (cong (deleteEntries @{fst fixtureDictionaries} 5)
        (trans (cong snapshotBindings (nativeChildRetireSnapshot r rOp found))
          (cong (replaceEntries @{fst fixtureDictionaries} 5 (retireFiber (freshFiber (smallComponent False) (ChildOf 2)))) rows))) algebra)

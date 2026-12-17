module DGamma.L2R65OwnerYield

import Data.List
import Data.List.Elem
import Data.Nat
import Decidable.Equality
import DGamma.Coeffects
import DGamma.Calculus
import DGamma.CP3
import DGamma.L2R10OrdinalData
import DGamma.L2R16AnchorStates
import DGamma.L2R64FalseObserver
import DGamma.L2R65YieldingOwner
import DGamma.L2R65FreshRanks
import DGamma.L2R65FreshProtocol

%default total
%unbound_implicits off

||| Native rank/cursor provenance at the observed opened owner row. No
||| insertion is licensed merely by a static component/tag pair.
export
0 ownerYield : (opened : SystemState Nat Bool (\_ => Unit) Unit String) ->
  (0 actual : lookupFiber {name = Nat} {key = Bool} {value = \_ => Unit} {world = Unit} {error = String}
    @{fst fixtureDictionaries} 6 (registry opened) = Just
      (setFiberLifecycle (freshFiber yieldingOwner Root) (Reloading (componentProgram yieldingOwner) id (ProviderView 5 EmptyView)))) ->
  ParentRegistrationYield freshProtocol (fst fixtureDictionaries) 6 (anchorComponent True) opened
ownerYield opened actual = MkParentRegistrationYield
  (setFiberLifecycle (freshFiber yieldingOwner Root) (Reloading (componentProgram yieldingOwner) id (ProviderView 5 EmptyView)))
  actual (head (componentProgram yieldingOwner)) [] id (ProviderView 5 EmptyView) Refl Here 1 2 Refl Refl 9 Refl Refl

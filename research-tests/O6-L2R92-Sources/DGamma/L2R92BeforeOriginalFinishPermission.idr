module DGamma.L2R92BeforeOriginalFinishPermission

import Data.DPair
import Data.List
import Decidable.Equality
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.L2R10OrdinalData
import DGamma.L2R11OpaqueCore
import DGamma.L2R86OriginalFinishPlan
import DGamma.L2R86FinishProvisionGuard

%default total
%unbound_implicits off

||| Pull permission back through the actual original Finish plan, using
||| the declaration-preserving write in either native Finish case.
export
0 beforeOriginalFinishPermission : (states : Nat -> SystemState Nat Bool (\_ => Unit) Unit String) ->
  (old : CoreNativePacket states) -> (comp : Component Bool (\_ => Unit) Unit String) ->
  (0 allowed : rootDeclaredProvisionsFree Nat Bool Unit String (\_ => Unit) (snd fixtureDictionaries) comp (states 3) = True) ->
  rootDeclaredProvisionsFree Nat Bool Unit String (\_ => Unit) (snd fixtureDictionaries) comp (states 2) = True
beforeOriginalFinishPermission states old comp allowed = case originalFinishPlan states old of
  (_ ** (found, plan)) => finishProvisionGuard (fst fixtureDictionaries) (snd fixtureDictionaries) 2
    (componentProvisions comp) (states 2) (states 3) found plan allowed

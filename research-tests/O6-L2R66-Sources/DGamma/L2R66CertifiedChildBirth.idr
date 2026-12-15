module DGamma.L2R66CertifiedChildBirth

import Data.DPair
import Data.List
import Data.Maybe
import Decidable.Equality
import DGamma.Coeffects
import DGamma.Calculus
import DGamma.Metatheory
import DGamma.CP4DeletionSelectedForeignOrchestration
import DGamma.L2R10OrdinalData
import DGamma.L2R16AnchorStates
import DGamma.L2R64FalseObserver
import DGamma.L2R65YieldingOwner
import DGamma.L2R65ChildBirth
import DGamma.L2R65TryChildBirth
import DGamma.L2R66DeclarationRoster
import DGamma.L2R66RosterDisjoint
import DGamma.L2R66RosterDisjointRead

%default total
%unbound_implicits off

||| Consume the original R65 observed birth decision. The two refusals
||| contradict independent facts about this exact opened registry.
export
0 certifiedChildBirth : (opened : SystemState Nat Bool (\_ => Unit) Unit String) ->
  (0 actual : lookupFiber {name = Nat} {key = Bool} {world = Unit} {error = String} {value = \_ => Unit}
    @{fst fixtureDictionaries} 6 (registry opened) = Just
      (setFiberLifecycle (freshFiber yieldingOwner Root) (Reloading (componentProgram yieldingOwner) id (ProviderView 5 EmptyView)))) ->
  (0 valid : registryWellFormed @{fst fixtureDictionaries} @{snd fixtureDictionaries} opened = True) ->
  (0 clear : rosterDisjoint (snd fixtureDictionaries) [True]
    (declarationRoster {name = Nat} {key = Bool} {world = Unit} {error = String} {value = \_ => Unit}
      (bindings (registry opened))) = True) ->
  (0 absent : lookupFiber {name = Nat} {key = Bool} {world = Unit} {error = String} {value = \_ => Unit}
    @{fst fixtureDictionaries} 7 (registry opened) = Nothing) -> ChildBirth opened
certifiedChildBirth opened actual valid clear absent = case tryChildBirth opened actual valid of
  Left (Left blocked) => case trans (sym blocked) nativeFree of Refl impossible
  Left (Right failedRead) =>
    case setFreshFromAbsent (fst fixtureDictionaries) 7 (freshFiber (anchorComponent True) (ChildOf 6)) (registry opened) absent of
      (_ ** positive) => void (nothingIsNotJust (trans (sym failedRead) positive))
  Right born => born
  where
    0 nativeFree : provisionsDisjointFrom {name = Nat} {key = Bool} {value = \_ => Unit} {world = Unit} {error = String}
      @{snd fixtureDictionaries} (componentProvisions (anchorComponent True)) (bindings (registry opened)) = True
    nativeFree = trans (sym (rosterDisjointRead (snd fixtureDictionaries) (componentProvisions (anchorComponent True))
      (bindings (registry opened)))) clear

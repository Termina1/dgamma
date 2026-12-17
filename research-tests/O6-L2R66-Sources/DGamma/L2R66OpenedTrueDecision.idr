module DGamma.L2R66OpenedTrueDecision

import Data.List
import Decidable.Equality
import DGamma.Coeffects
import DGamma.Calculus
import DGamma.Metatheory
import DGamma.CP5RankedEarlyApplicabilitySpike
import DGamma.L2R10OrdinalData
import DGamma.L2R64FalseObserver
import DGamma.L2R65YieldingOwner
import DGamma.L2R65OwnerArrival
import DGamma.L2R66DeclarationRoster
import DGamma.L2R66RosterDisjoint
import DGamma.L2R66CheckedInsertRoster
import DGamma.L2R66CheckedLiveRoster

%default total
%unbound_implicits off

||| Owner6's actual birth adds a keyless head. Its Begin is a static
||| replacement on that very registry, so the selected True guard remains.
export
0 openedTrueDecision : {start : SystemState Nat Bool (\_ => Unit) Unit String} ->
  {provider : Fiber Nat Bool (\_ => Unit) Unit String} -> (arrived : OwnerArrival start provider) ->
  (opening : CheckedEarlyApplication Nat Bool Unit String (\_ => Unit) (fst fixtureDictionaries) (snd fixtureDictionaries)
    (ownerBorn arrived) (LBegin 6) LBeginTag) ->
  (0 actual : lookupFiber {name = Nat} {key = Bool} {world = Unit} {error = String} {value = \_ => Unit}
    @{fst fixtureDictionaries} 6 (registry (earlyApplicationFinal opening)) = Just
      (setFiberLifecycle (freshFiber yieldingOwner Root) (Reloading (componentProgram yieldingOwner) id (ProviderView 5 EmptyView)))) ->
  (0 clear : rosterDisjoint (snd fixtureDictionaries) [True]
    (declarationRoster {name = Nat} {key = Bool} {world = Unit} {error = String} {value = \_ => Unit}
      (bindings (registry (afterOldRemove arrived)))) = True) ->
  rosterDisjoint (snd fixtureDictionaries) [True]
    (declarationRoster {name = Nat} {key = Bool} {world = Unit} {error = String} {value = \_ => Unit}
      (bindings (registry (earlyApplicationFinal opening)))) = True
openedTrueDecision arrived opening actual clear =
  trans (cong (rosterDisjoint (snd fixtureDictionaries) [True])
    (checkedLiveRoster (fst fixtureDictionaries) (snd fixtureDictionaries) (LBegin 6) LBeginTag (ownerBorn arrived)
      (earlyApplicationFinal opening) (earlyApplicationChecked opening) (freshFiber yieldingOwner Root)
      (setFiberLifecycle (freshFiber yieldingOwner Root) (Reloading (componentProgram yieldingOwner) id (ProviderView 5 EmptyView)))
      (freshOwnerFound arrived) actual))
    (trans (cong (rosterDisjoint (snd fixtureDictionaries) [True])
      (checkedInsertRoster (fst fixtureDictionaries) (snd fixtureDictionaries) 6 Root yieldingOwner
        (afterOldRemove arrived) (ownerBorn arrived) (ownerInserted arrived))) clear)

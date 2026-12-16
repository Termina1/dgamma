module DGamma.L2R69ArrivalRootCuts

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.L2R10OrdinalData
import DGamma.L2R32PhysicalCuts
import DGamma.L2R32ProductionCut
import DGamma.L2R32RouteBirths
import DGamma.L2R65ArrivalTape
import DGamma.L2R65OwnerArrival
import DGamma.L2R65YieldingOwner
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| Root6's actual arrival is preceded by old Root4's Retire and Remove.
||| The input classification belongs to that checked Remove source.
export
0 arrivalRootCuts : {initial, start : SystemState Nat Bool (\_ => Unit) Unit String} ->
  {provider : Fiber Nat Bool (\_ => Unit) Unit String} -> (prior : Transitions initial start) ->
  (arrived : OwnerArrival start provider) ->
  (0 input : rootInputAtSource Nat Bool Unit String (\_ => Unit) (fst fixtureDictionaries)
    (ORemove 4) (afterOldRetire arrived) = True) ->
  NativeCutFacts (RootBirthAtCut (fst fixtureDictionaries) (snd fixtureDictionaries)) prior (arrivalTape arrived)
arrivalRootCuts prior arrived input = NativeCutStep retireFact
  (NativeCutStep removeFact
    (NativeCutStep (alignedRootBirthFact (fst fixtureDictionaries) (snd fixtureDictionaries)
      (appendTransitions retired (MoreTransitions removeEdge NoTransitions))
      6 yieldingOwner OInsertTag (ownerInserted arrived) (AfterProductionBarrier retired removeEdge (Right input))) NativeCutEnd))
  where
    0 retireEdge : Transition start (afterOldRetire arrived)
    retireEdge = Fired (fst fixtureDictionaries) (snd fixtureDictionaries) (ORetire 4) ORetireTag (oldRetired arrived)

    0 retired : Transitions initial (afterOldRetire arrived)
    retired = appendTransitions prior (MoreTransitions retireEdge NoTransitions)

    0 removeEdge : Transition (afterOldRetire arrived) (afterOldRemove arrived)
    removeEdge = Fired (fst fixtureDictionaries) (snd fixtureDictionaries) (ORemove 4) ORemoveTag (oldRemoved arrived)

    0 retireFact : RootBirthAtCut (fst fixtureDictionaries) (snd fixtureDictionaries) prior retireEdge
    retireFact _ _ Refl impossible

    0 removeFact : RootBirthAtCut (fst fixtureDictionaries) (snd fixtureDictionaries) retired removeEdge
    removeFact _ _ Refl impossible

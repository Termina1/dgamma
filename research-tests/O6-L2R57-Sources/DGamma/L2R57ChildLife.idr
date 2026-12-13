module DGamma.L2R57ChildLife

import Data.List
import Decidable.Equality
import DGamma.Coeffects
import DGamma.Calculus
import DGamma.CP3
import DGamma.L2R10OrdinalData
import DGamma.L2R34Protocol
import DGamma.L2R35LeafSuffix

%default total
%unbound_implicits off

||| Native Child3 suffix on a supplied reached cut; its endpoint is owned
||| by the checked pair. Record the reached active row and CP3 edge checks.
public export
record ChildThreeLife (start : SystemState Nat Bool (\_ => Unit) Unit String) where
  constructor MkChildThreeLife
  childReached : SystemState Nat Bool (\_ => Unit) Unit String
  0 childPair : EmptyLeafLife (fst fixtureDictionaries) (snd fixtureDictionaries) [3] start childReached
  0 childActiveRow : lookupFiber @{fst fixtureDictionaries} 3 (registry childReached) = Just
    (setFiberLifecycle (freshFiber (siblingProgram []) (ChildOf 0)) (Active id EmptyView))
  0 childTotal : TraceComponentsTotal (fst fixtureDictionaries) (snd fixtureDictionaries)
    (leafLifeTrace (fst fixtureDictionaries) (snd fixtureDictionaries) childPair)

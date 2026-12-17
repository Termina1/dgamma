module DGamma.L2R65ChildBirth

import Data.List
import Decidable.Equality
import DGamma.Coeffects
import DGamma.Calculus
import DGamma.CP3
import DGamma.L2R10OrdinalData
import DGamma.L2R16AnchorStates
import DGamma.L2R65FreshProtocol

%default total
%unbound_implicits off

||| Successful branch of the genuine fresh-child attempt. The True
||| guard is evidence read at the opened source, not a premise imported
||| from the failed old-root clearance seam.
public export
record ChildBirth (opened : SystemState Nat Bool (\_ => Unit) Unit String) where
  constructor MkChildBirth
  childBorn : SystemState Nat Bool (\_ => Unit) Unit String
  0 childInserted : checkedApplyAction @{fst fixtureDictionaries} @{snd fixtureDictionaries}
    (OInsert 7 (ChildOf 6) (anchorComponent True)) opened = Just (OInsertTag, childBorn)
  0 childYield : ParentRegistrationYield freshProtocol (fst fixtureDictionaries) 6 (anchorComponent True) opened
  0 sourceTrueFree : provisionsDisjointFrom {name = Nat} {key = Bool} {value = \_ => Unit} {world = Unit} {error = String}
    @{snd fixtureDictionaries} (componentProvisions (anchorComponent True)) (bindings (registry opened)) = True
  0 childFound : lookupFiber {name = Nat} {key = Bool} {value = \_ => Unit} {world = Unit} {error = String}
    @{fst fixtureDictionaries} 7 (registry childBorn) = Just (freshFiber (anchorComponent True) (ChildOf 6))
  0 childHasNoChildren : hasChild {name = Nat} {key = Bool} {value = \_ => Unit} {world = Unit} {error = String}
    @{fst fixtureDictionaries} 7 (registry childBorn) = False
  0 childKeepsOwner : lookupFiber {name = Nat} {key = Bool} {value = \_ => Unit} {world = Unit} {error = String}
    @{fst fixtureDictionaries} 6 (registry childBorn) = lookupFiber @{fst fixtureDictionaries} 6 (registry opened)
  0 childKeepsProvider : lookupFiber {name = Nat} {key = Bool} {value = \_ => Unit} {world = Unit} {error = String}
    @{fst fixtureDictionaries} 5 (registry childBorn) = lookupFiber @{fst fixtureDictionaries} 5 (registry opened)

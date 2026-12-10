module DGamma.L2R38Root45Cells

import Builtin
import Prelude.Basics
import Prelude.Types
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.L2R10OrdinalData
import DGamma.L2R16AnchorStates
import DGamma.L2R34Protocol
import DGamma.L2R34Native
import DGamma.L2R35LeafSuffix
import DGamma.L2R36LeafFinish
import DGamma.L2R36LeafLookups
import DGamma.L2R36SiblingCells
import DGamma.L2R37LeafValid
import DGamma.L2R38Root4Frame
import Data.List
import Data.List.Elem
import Data.Maybe
import Decidable.Equality

%default total
%unbound_implicits off

||| All final cell facts remain pointwise; no equality of registry lists.
public export
record Root45Cells (0 end : SystemState Nat Bool (\key => Unit) Unit String) where
  constructor MkRoot45Cells
  0 activeChild3 : lookupFiber {name = Nat} {key = Bool} {world = Unit} {error = String} {value = \k => Unit} @{fst fixtureDictionaries} 3 (registry end) =
    Just (setFiberLifecycle (freshFiber (siblingProgram []) (ChildOf 0)) (Active id EmptyView))
  0 activeRoot4 : lookupFiber {name = Nat} {key = Bool} {world = Unit} {error = String} {value = \k => Unit} @{fst fixtureDictionaries} 4 (registry end) =
    Just (setFiberLifecycle (freshFiber (anchorComponent True) Root) (Active id EmptyView))
  0 activeRoot5 : lookupFiber {name = Nat} {key = Bool} {world = Unit} {error = String} {value = \k => Unit} @{fst fixtureDictionaries} 5 (registry end) =
    Just (setFiberLifecycle (freshFiber (anchorComponent False) Root) (Active id EmptyView))
  0 otherAfter45 : (n : Nat) -> (0 notThree : Not (n = 3)) -> (0 notFour : Not (n = 4)) -> (0 notFive : Not (n = 5)) ->
    lookupFiber {name = Nat} {key = Bool} {world = Unit} {error = String} {value = \k => Unit} @{fst fixtureDictionaries} n (registry end) =
      lookupFiber {name = Nat} {key = Bool} {world = Unit} {error = String} {value = \k => Unit} @{fst fixtureDictionaries} n (registry (siblingState 14))
  0 monitorAfter45 : registryWellFormed @{fst fixtureDictionaries} @{snd fixtureDictionaries} end = True

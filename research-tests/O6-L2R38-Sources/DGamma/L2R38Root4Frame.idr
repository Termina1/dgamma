module DGamma.L2R38Root4Frame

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
import Data.List
import Data.List.Elem
import Data.Maybe
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| Pointwise observations across one checked Root4 life. Untouched
||| includes lookup failure, not just Fibers that are still installed.
public export
record Root4Frame (0 before, after : SystemState Nat Bool (\key => Unit) Unit String) where
  constructor MkRoot4Frame
  0 cellsBeforeRoot4 : SiblingFinishedCells before
  0 root4Foreign : (n : Nat) -> (0 other : Not (n = 4)) ->
    lookupFiber {name = Nat} {key = Bool} {world = Unit} {error = String} {value = \k => Unit}
      @{fst fixtureDictionaries} n (registry after) = lookupFiber @{fst fixtureDictionaries} n (registry before)
  0 root4CheckedActive :
    lookupFiber {name = Nat} {key = Bool} {world = Unit} {error = String} {value = \k => Unit}
      @{fst fixtureDictionaries} 4 (registry after) =
        Just (setFiberLifecycle (freshFiber (anchorComponent True) Root) (Active id EmptyView))
  0 root4Monitor : registryWellFormed @{fst fixtureDictionaries} @{snd fixtureDictionaries} after = True

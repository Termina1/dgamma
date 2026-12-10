module DGamma.L2R37Root4

import Builtin
import Prelude.Basics
import Prelude.Interfaces
import Prelude.Types
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.L2R10OrdinalData
import DGamma.L2R16AnchorStates
import DGamma.L2R30ReleaseRoutes
import DGamma.L2R34Protocol
import DGamma.L2R34Native
import DGamma.L2R34Release
import DGamma.L2R35LeafSuffix
import DGamma.L2R36SiblingCells
import DGamma.L2R37RootLife
import Data.DPair
import Data.Fin
import Data.List
import Data.List.Elem
import Data.Maybe
import Data.Nat
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| Root4 is the existing physical keyed root, not an inserted replacement.
||| Its actual cut can be either side of the placed Child3 pair.
export
0 startSupportedRoot4 : (cut : SystemState Nat Bool (\key => Unit) Unit String) ->
  (0 cells : SiblingFinishedCells cut) ->
  (0 valid : registryWellFormed @{fst fixtureDictionaries} @{snd fixtureDictionaries} cut = True) ->
  (end : SystemState Nat Bool (\key => Unit) Unit String **
    EmptyLeafLife (fst fixtureDictionaries) (snd fixtureDictionaries) [4] cut end)
startSupportedRoot4 cut cells valid = openAndFinishRoot 4 True cut read valid
  where
    0 apart : Not (the Nat 4 = 3)
    apart Refl impossible
    0 read : lookupFiber {name = Nat} {key = Bool} {world = Unit} {error = String}
      {value = \k => Unit} @{fst fixtureDictionaries} 4 (registry cut) = Just (freshFiber (anchorComponent True) Root)
    read = otherFinishedCell cells 4 apart

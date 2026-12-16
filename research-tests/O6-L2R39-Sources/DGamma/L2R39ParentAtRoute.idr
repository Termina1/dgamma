module DGamma.L2R39ParentAtRoute

import Builtin
import Prelude.Basics
import Prelude.Interfaces
import Prelude.Types
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.L2R10OrdinalData
import DGamma.L2R16AnchorStates
import DGamma.L2R27Program
import DGamma.L2R30ReleaseRoutes
import DGamma.L2R30RoutedReleaseEpisode
import DGamma.L2R30SourceReleaseTail
import DGamma.L2R34Protocol
import DGamma.L2R34Native
import DGamma.L2R34Schedule
import DGamma.L2R35LeafSuffix
import DGamma.L2R36LeafLookups
import DGamma.L2R36SiblingCells
import DGamma.L2R36PlacedPair
import DGamma.L2R38ReturnedRoot4At
import DGamma.L2R39CellReadback
import DGamma.L2R39ParentStem
import Data.List
import Data.List.Elem
import Data.Maybe
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| Read back parent0 over the real foreign Child3 suffix, rather than
||| moving a later activity bit to an independently named boundary.
export
0 activeAtReturnedRelease : {0 aCut : SystemState Nat Bool (\key => Unit) Unit String} ->
  {0 original : Transitions (siblingState 0) aCut} -> (run : ReturnedRoot4At original) ->
  supportedActiveAt @{fst fixtureDictionaries} 0 (routeBAPriorCut run) = True
activeAtReturnedRelease run = fst (activeInstalledAtFromCell (fst fixtureDictionaries) 0 (routeBAPriorCut run)
  (siblingFrame 3) (trans (sym unchangedByChild) atChildFinish) Refl)
  where
    0 apart : Not (the Nat 0 = 3)
    apart Refl impossible
    0 outside : Not (Elem (the Nat 0) [3])
    outside Here impossible
    outside (There beyond) = absurd beyond
    0 unchangedByChild : lookupFiber {name = Nat} {key = Bool} {world = Unit} {error = String} {value = \k => Unit} @{fst fixtureDictionaries} 0 (registry (childBAEnd run)) =
      lookupFiber {name = Nat} {key = Bool} {world = Unit} {error = String} {value = \k => Unit} @{fst fixtureDictionaries} 0 (registry (routeBAPriorCut run))
    unchangedByChild = leafLifeForeignLookup (fst fixtureDictionaries) (snd fixtureDictionaries) 0 outside (childBALife run)
    0 atChildFinish : lookupFiber {name = Nat} {key = Bool} {world = Unit} {error = String} {value = \k => Unit} @{fst fixtureDictionaries} 0 (registry (childBAEnd run)) = Just (siblingFrame 3)
    atChildFinish = otherFinishedCell (actualFinishedRegistry (root4PriorPlacement run)) 0 apart

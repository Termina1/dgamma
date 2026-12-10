module DGamma.L2R39ReturnedParentBlock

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
import DGamma.L2R30LeafFrames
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
import DGamma.L2R39ParentAtRoute
import DGamma.L2R39ParentStem
import Data.List
import Data.List.Elem
import Data.Maybe
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| Attach to the returned [2,1] route itself, including both checked roots.
||| The first attached root is enabled by the actual released True key;
||| the ordered bundle adapter supplies the rest of the physical tail.
export
0 parentBlockAtRelease : {0 aCut : SystemState Nat Bool (\key => Unit) Unit String} ->
  {0 original : Transitions (siblingState 0) aCut} -> (run : ReturnedRoot4At original) ->
  LocatedOpenEpisodeBlock Nat Bool Unit String (\key => Unit) (fst fixtureDictionaries) (snd fixtureDictionaries) 0
    (appendTransitions siblingPrefix (releaseRouteTrace (routeBAPrior run)))
parentBlockAtRelease run = replace {p = \past =>
    LocatedOpenEpisodeBlock Nat Bool Unit String (\key => Unit) (fst fixtureDictionaries) (snd fixtureDictionaries) 0
      (appendTransitions past (releaseRouteTrace (routeBAPrior run)))} parentStemAsPrefix
  (productionTailBlock (attachRoutedLastLeaf (fst fixtureDictionaries) (snd fixtureDictionaries)
    0 1 4 (anchorComponent True) () (registry (siblingState 10)) [2] siblingParentStem
    readyA (snd siblingRoster) distinct True Here Here (routeBAPrior run) (activeAtReturnedRelease run)))
  where
    0 readyA : ReadyLeaf Nat Bool Unit String (\k => Unit) (fst fixtureDictionaries) 0 1 (registry (siblingState 10))
    readyA = MkReadyLeaf (retireFiber (freshFiber (anchorComponent True) (ChildOf 0))) Refl Refl Refl Refl Refl
    0 distinct : Not (Elem (the Nat 1) [2])
    distinct Here impossible
    distinct (There beyond) = absurd beyond

module DGamma.L2R50OrderedSelection

import Builtin
import Prelude.Basics
import Prelude.Interfaces
import Prelude.Types
import Data.Bool
import Data.DPair
import Data.List
import Data.List.Elem
import Data.Nat
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.Coeffects
import DGamma.L2R10OrdinalData
import DGamma.L2R34Native
import DGamma.L2R35LeafSuffix
import DGamma.L2R45Roots
import DGamma.L2R39ReachedWindows
import DGamma.L2R47LeafWindows
import DGamma.L2R47Original
import DGamma.L2R47Order
import DGamma.L2R47ParentWindow
import DGamma.L2R48BoundWindows
import DGamma.L2R48ReturnedOrder
import DGamma.L2R48OrderMatrix
import DGamma.Metatheory
import DGamma.L2R16AnchorStates
import DGamma.L2R30ReleaseRoutes
import DGamma.L2R34Protocol
import DGamma.L2R39ParentStem
import DGamma.CP5RankedEarlyApplicabilitySpike
import DGamma.L2R44CanonicalRun
import DGamma.L2R45Source
import DGamma.L2R45Call
import DGamma.L2R47Route
import DGamma.L2R45Survivor
import DGamma.L2R50ActualGaps

%default total
%unbound_implicits off

||| One choice of four windows. The order field refers to this very
||| selector at the caller's membership proofs.
public export
record OrderedFour {0 first, end : SystemState Nat Bool (\key => Unit) Unit String}
  (0 run : Transitions first end) where
  constructor MkOrderedFour
  0 selectedWindow : (actor : Nat) -> Elem actor [0,3,4,5] ->
    LocatedOpenEpisodeBlock Nat Bool Unit String (\key => Unit) (fst fixtureDictionaries) (snd fixtureDictionaries) actor run
  0 selectedBefore : (earlier, later : Nat) ->
    (early : Elem earlier [0,3,4,5]) -> (late : Elem later [0,3,4,5]) -> BeforeIn earlier later [0,3,4,5] ->
    BlockBefore Nat Bool Unit String (\key => Unit) (fst fixtureDictionaries) (snd fixtureDictionaries) run
      earlier later (selectedWindow earlier early) (selectedWindow later late)

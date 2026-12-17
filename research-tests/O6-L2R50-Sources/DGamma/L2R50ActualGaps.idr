module DGamma.L2R50ActualGaps

import Builtin
import Prelude.Basics
import Prelude.Interfaces
import Prelude.Types
import Data.Bool
import Data.DPair
import Data.Nat
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.Coeffects
import DGamma.L2R10OrdinalData
import DGamma.Metatheory
import DGamma.L2R16AnchorStates
import DGamma.L2R30ReleaseRoutes
import DGamma.L2R34Protocol
import DGamma.L2R34Native
import DGamma.L2R35LeafSuffix
import DGamma.L2R39ParentStem
import DGamma.CP5RankedEarlyApplicabilitySpike
import DGamma.L2R44CanonicalRun
import DGamma.L2R45Source
import DGamma.L2R45Call
import DGamma.L2R47Route
import DGamma.L2R45Survivor
import DGamma.L2R45Roots
import DGamma.L2R47LeafWindows
import DGamma.L2R47Order
import DGamma.L2R48BoundWindows
import DGamma.L2R48ReturnedOrder

%default total
%unbound_implicits off

||| Root5's own nominated window opens at Root4's through-cut. Both
||| readbacks name the same physical prefix, not merely the same state.
export
0 returned45ChosenGap : BlockBefore Nat Bool Unit String (\key => Unit)
  (fst fixtureDictionaries) (snd fixtureDictionaries)
  canonicalRootsTape 4 5 (placedWindow actualFourthCutWindow) (placedWindow actualFifthCutWindow)
returned45ChosenGap = adjacent actualFourthCutWindow actualFifthCutWindow
  where
    0 adjacent : {0 first, start, shared, finish, end : SystemState Nat Bool (\key => Unit) Unit String} ->
      {0 whole : Transitions first end} ->
      {0 past : Transitions first start} -> {0 bookend : Transitions first shared} ->
      {0 upto : Transitions first finish} ->
      (four : WindowAtNativeCuts 4 whole past bookend) -> (five : WindowAtNativeCuts 5 whole bookend upto) ->
      BlockBefore Nat Bool Unit String (\key => Unit) (fst fixtureDictionaries) (snd fixtureDictionaries)
        whole 4 5 (placedWindow four) (placedWindow five)
    adjacent {bookend} four five = orderByPhysicalGap (placedWindow four) (placedWindow five)
      bookend bookend (readsNativeThrough four) (readsNativeStart five)
      NoTransitions (sym (appendEmptyFuture bookend))

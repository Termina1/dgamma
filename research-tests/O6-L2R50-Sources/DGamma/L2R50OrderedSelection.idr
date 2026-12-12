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

||| Build an order indexed by the nominated windows, from three physical
||| adjacent gaps. The remaining comparisons include the intervening lives.
export
0 orderFromAdjacentWindows : {0 first, end : SystemState Nat Bool (\key => Unit) Unit String} ->
  {0 run : Transitions first end} ->
  (z : LocatedOpenEpisodeBlock Nat Bool Unit String (\key => Unit) (fst fixtureDictionaries) (snd fixtureDictionaries) 0 run) ->
  (c : LocatedOpenEpisodeBlock Nat Bool Unit String (\key => Unit) (fst fixtureDictionaries) (snd fixtureDictionaries) 3 run) ->
  (f : LocatedOpenEpisodeBlock Nat Bool Unit String (\key => Unit) (fst fixtureDictionaries) (snd fixtureDictionaries) 4 run) ->
  (g : LocatedOpenEpisodeBlock Nat Bool Unit String (\key => Unit) (fst fixtureDictionaries) (snd fixtureDictionaries) 5 run) ->
  (0 gap03 : BlockBefore Nat Bool Unit String (\key => Unit) (fst fixtureDictionaries) (snd fixtureDictionaries) run 0 3 z c) ->
  (0 gap34 : BlockBefore Nat Bool Unit String (\key => Unit) (fst fixtureDictionaries) (snd fixtureDictionaries) run 3 4 c f) ->
  (0 gap45 : BlockBefore Nat Bool Unit String (\key => Unit) (fst fixtureDictionaries) (snd fixtureDictionaries) run 4 5 f g) ->
  (0 unique : UniqueKeys (the (List Nat) [0,3,4,5])) -> OrderedFour run
orderFromAdjacentWindows {run} z c f g gap03 gap34 gap45 unique =
  MkOrderedFour choose (orderedFromPositionalTable unique matrix)
  where
    0 At : Nat -> Type
    At actor = LocatedOpenEpisodeBlock Nat Bool Unit String (\key => Unit) (fst fixtureDictionaries) (snd fixtureDictionaries) actor run
    0 Cells : List Nat -> Type
    Cells [] = Unit
    Cells (actor :: rest) = (At actor, Cells rest)
    0 walk : {0 actor : Nat} -> (order : List Nat) -> Cells order -> Elem actor order -> At actor
    walk [] _ absent = absurd absent
    walk (_ :: _) (found, _) Here = found
    walk (_ :: rest) (_, tail) (There later) = walk rest tail later
    0 choose : (a : Nat) -> Elem a [0,3,4,5] -> At a
    choose a p = walk [0,3,4,5] (z, (c, (f, (g, ())))) p
    0 matrix : PositionalTable (the (List Nat) [0,3,4,5]) (Right (\x, y, p, q =>
      BlockBefore Nat Bool Unit String (\key => Unit) (fst fixtureDictionaries) (snd fixtureDictionaries) run
        x y (choose x p) (choose y q)))
    matrix = ExtendPositionMatrix
      (ExtendPositionRow gap03 (ExtendPositionRow gap04 (ExtendPositionRow gap05 EmptyPositionRow)))
      (ExtendPositionMatrix (ExtendPositionRow gap34 (ExtendPositionRow gap35 EmptyPositionRow))
        (ExtendPositionMatrix (ExtendPositionRow gap45 EmptyPositionRow)
          (ExtendPositionMatrix EmptyPositionRow EmptyPositionMatrix)))
      where
        0 gap04 : BlockBefore Nat Bool Unit String (\key => Unit) (fst fixtureDictionaries) (snd fixtureDictionaries) run 0 4 z f
        gap04 = composePhysicalBlockOrder z c f gap03 gap34
        0 gap35 : BlockBefore Nat Bool Unit String (\key => Unit) (fst fixtureDictionaries) (snd fixtureDictionaries) run 3 5 c g
        gap35 = composePhysicalBlockOrder c f g gap34 gap45
        0 gap05 : BlockBefore Nat Bool Unit String (\key => Unit) (fst fixtureDictionaries) (snd fixtureDictionaries) run 0 5 z g
        gap05 = composePhysicalBlockOrder z c g gap03 gap35

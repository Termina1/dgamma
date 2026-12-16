module DGamma.L2R48BoundWindows

import Builtin
import Prelude.Basics
import Prelude.Interfaces
import Prelude.Types
import Data.Bool
import Data.Nat
import Data.DPair
import Data.List
import Data.List.Elem
import Data.Maybe
import Decidable.Equality
import Decidable.Decidable
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.Metatheory
import DGamma.L2R10OrdinalData
import DGamma.L2R35LeafSuffix
import DGamma.L2R39LeafBlock
import DGamma.L2R47Order

%default total
%unbound_implicits off


||| A nominal window and its exact native prefix readbacks. The two
||| dependent pairs identify states AND trace prefixes; no lookup by name.
public export
record WindowAtNativeCuts {0 first, start, finish, end : SystemState Nat Bool (\key => Unit) Unit String}
  (0 actor : Nat) (0 actual : Transitions first end)
  (0 past : Transitions first start) (0 through : Transitions first finish) where
  constructor MkWindowAtNativeCuts
  0 placedWindow : LocatedOpenEpisodeBlock Nat Bool Unit String (\key => Unit) (fst fixtureDictionaries) (snd fixtureDictionaries) actor actual
  0 readsNativeStart : windowStartCut placedWindow = (start ** past)
  0 readsNativeThrough : windowThroughCut placedWindow = (finish ** through)


||| Select the window and both cut equations in the same native
||| singleton branch. There is no comparison of two proof arguments.
export
0 locateSingletonWithCuts : (actor : Nat) ->
  {0 first, start, finish, end : SystemState Nat Bool (\key => Unit) Unit String} ->
  (past : Transitions first start) -> (life : EmptyLeafLife (fst fixtureDictionaries) (snd fixtureDictionaries) [actor] start finish) ->
  (future : Transitions finish end) ->
  (0 before : NoLifecycleBy actor past) -> (0 after : NoLifecycleBy actor future) ->
  (0 installed : installedAt @{fst fixtureDictionaries} actor finish = True) ->
  (0 active : supportedActiveAt @{fst fixtureDictionaries} actor end = True) ->
  {0 actual : Transitions first end} ->
  (0 shape : appendTransitions past (appendTransitions (leafLifeTrace (fst fixtureDictionaries) (snd fixtureDictionaries) life) future) = actual) ->
  WindowAtNativeCuts actor actual past (appendTransitions past (leafLifeTrace (fst fixtureDictionaries) (snd fixtureDictionaries) life))
locateSingletonWithCuts actor past life future before after installed active shape =
  MkWindowAtNativeCuts
    (reframePhysicalBlock (positionSingletonLeaf (fst fixtureDictionaries) (snd fixtureDictionaries)
      actor past life future before after installed active) shape)
    (fst (readSingletonCuts (fst fixtureDictionaries) (snd fixtureDictionaries)
      actor past life future before after installed active shape))
    (snd (readSingletonCuts (fst fixtureDictionaries) (snd fixtureDictionaries)
      actor past life future before after installed active shape))


||| The terminal window's empty suffix is a trace identity, not a
||| claim that earlier physical gaps are empty.
export
0 appendEmptyFuture : {0 first, end : SystemState Nat Bool (\key => Unit) Unit String} ->
  (run : Transitions first end) -> appendTransitions run NoTransitions = run
appendEmptyFuture NoTransitions = Refl
appendEmptyFuture (MoreTransitions step rest) = cong (MoreTransitions step) (appendEmptyFuture rest)


||| A penultimate singleton keyed to the left-associated trajectory.
export
0 locatePenultimateWithCuts : (actor : Nat) ->
  {0 first, start, finish, end : SystemState Nat Bool (\key => Unit) Unit String} ->
  (past : Transitions first start) -> (life : EmptyLeafLife (fst fixtureDictionaries) (snd fixtureDictionaries) [actor] start finish) ->
  (future : Transitions finish end) ->
  (0 before : NoLifecycleBy actor past) -> (0 after : NoLifecycleBy actor future) ->
  (0 installed : installedAt @{fst fixtureDictionaries} actor finish = True) ->
  (0 active : supportedActiveAt @{fst fixtureDictionaries} actor end = True) ->
  WindowAtNativeCuts actor (appendTransitions (appendTransitions past (leafLifeTrace (fst fixtureDictionaries) (snd fixtureDictionaries) life)) future)
    past (appendTransitions past (leafLifeTrace (fst fixtureDictionaries) (snd fixtureDictionaries) life))
locatePenultimateWithCuts actor past life future before after installed active =
  locateSingletonWithCuts actor past life future before after installed active
    (sym (appendTransitionsAssociative past (leafLifeTrace (fst fixtureDictionaries) (snd fixtureDictionaries) life) future))


||| A terminal checked life carries the same two cut readbacks.
export
0 locateTerminalWithCuts : (actor : Nat) ->
  {0 first, start, end : SystemState Nat Bool (\key => Unit) Unit String} ->
  (past : Transitions first start) -> (life : EmptyLeafLife (fst fixtureDictionaries) (snd fixtureDictionaries) [actor] start end) ->
  (0 before : NoLifecycleBy actor past) ->
  (0 installed : installedAt @{fst fixtureDictionaries} actor end = True) ->
  (0 active : supportedActiveAt @{fst fixtureDictionaries} actor end = True) ->
  WindowAtNativeCuts actor (appendTransitions past (leafLifeTrace (fst fixtureDictionaries) (snd fixtureDictionaries) life)) past (appendTransitions past (leafLifeTrace (fst fixtureDictionaries) (snd fixtureDictionaries) life))
locateTerminalWithCuts actor past life before installed active =
  locateSingletonWithCuts actor past life NoTransitions before NoLifecycleByEnd installed active
    (cong (appendTransitions past) (appendEmptyFuture (leafLifeTrace (fst fixtureDictionaries) (snd fixtureDictionaries) life)))

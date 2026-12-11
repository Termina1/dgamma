module DGamma.R226TwoWindowDecomposition

import DGamma.CP3
import DGamma.Calculus
import DGamma.Metatheory
import DGamma.CP5O19SurfaceSpike
import DGamma.CP5O19ReachedDecompositionSpike
import Data.List
import Data.List.Elem
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off
||| The two positions select their own native windows, without comparing
||| names or asking a separate, opaque decomposition for its chosen block.
public export
twoWindowSelect :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {first, second : name} ->
  {initial, finalState : SystemState name key value world error} ->
  {trace : Transitions initial finalState} ->
  LocatedOpenEpisodeBlock name key world error value nameEq keyEq first trace ->
  LocatedOpenEpisodeBlock name key world error value nameEq keyEq second trace ->
  (actor : name) -> Elem actor [first, second] ->
  LocatedOpenEpisodeBlock name key world error value nameEq keyEq actor trace
twoWindowSelect firstWindow secondWindow _ Here = firstWindow
twoWindowSelect firstWindow secondWindow _ (There Here) = secondWindow
twoWindowSelect firstWindow secondWindow _ (There (There absent)) impossible

||| The only actual strict order has the first window before the second.
||| Every alternative proof position is eliminated structurally or by distinctness.
export
twoWindowOrder :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {first, second : name} ->
  {initial, finalState : SystemState name key value world error} ->
  {trace : Transitions initial finalState} ->
  (firstWindow : LocatedOpenEpisodeBlock name key world error value nameEq keyEq first trace) ->
  (secondWindow : LocatedOpenEpisodeBlock name key world error value nameEq keyEq second trace) ->
  (distinct : Not (first = second)) ->
  (ordered : BlockBefore name key world error value nameEq keyEq trace first second firstWindow secondWindow) ->
  (early, late : name) ->
  (earlyIn : Elem early [first, second]) -> (lateIn : Elem late [first, second]) ->
  BeforeIn early late [first, second] ->
  BlockBefore name key world error value nameEq keyEq trace early late
    (twoWindowSelect firstWindow secondWindow early earlyIn)
    (twoWindowSelect firstWindow secondWindow late lateIn)
twoWindowOrder _ _ _ ordered _ _ Here (There Here) (BeforeHere Here) = ordered
twoWindowOrder _ _ distinct _ _ _ Here Here (BeforeHere Here) = void (distinct Refl)
twoWindowOrder _ _ distinct _ _ _ (There Here) _ (BeforeHere Here) = void (distinct Refl)
twoWindowOrder _ _ _ _ _ _ (There (There empty)) _ (BeforeHere Here) impossible
twoWindowOrder _ _ _ _ _ _ Here (There (There empty)) (BeforeHere Here) impossible
twoWindowOrder _ _ _ _ _ _ _ _ (BeforeHere (There empty)) impossible
twoWindowOrder _ _ _ _ _ _ _ _ (BeforeThere (BeforeHere empty)) impossible
twoWindowOrder _ _ _ _ _ _ _ _ (BeforeThere (BeforeThere empty)) impossible

||| Build the nominal record; coverage does not mention its selector.
public export
twoWindowNominal :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {first, second : name} ->
  {initial, finalState : SystemState name key value world error} ->
  {trace : Transitions initial finalState} ->
  (firstWindow : LocatedOpenEpisodeBlock name key world error value nameEq keyEq first trace) ->
  (secondWindow : LocatedOpenEpisodeBlock name key world error value nameEq keyEq second trace) ->
  (distinct : Not (first = second)) ->
  (ordered : BlockBefore name key world error value nameEq keyEq trace first second firstWindow secondWindow) ->
  LifecycleActorsCovered [first, second] trace ->
  ActorBlockDecomposition name key world error value nameEq keyEq [first, second] trace
twoWindowNominal {trace} firstWindow secondWindow distinct ordered covered =
  MkActorBlockDecomposition
    (twoWindowSelect firstWindow secondWindow)
    (twoWindowOrder firstWindow secondWindow distinct ordered)
    (\early, late, earlyIn, lateIn, before =>
      o19OrderedBlockRangesDisjoint trace
        (twoWindowSelect firstWindow secondWindow early earlyIn)
        (twoWindowSelect firstWindow secondWindow late lateIn)
        (twoWindowOrder firstWindow secondWindow distinct ordered early late earlyIn lateIn before))
    covered

||| Canonical head membership reduces to its native window by construction.
export
0 twoWindowSelectHead :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {first, second : name} ->
  {initial, finalState : SystemState name key value world error} ->
  {trace : Transitions initial finalState} ->
  (firstWindow : LocatedOpenEpisodeBlock name key world error value nameEq keyEq first trace) ->
  (secondWindow : LocatedOpenEpisodeBlock name key world error value nameEq keyEq second trace) ->
  (distinct : Not (first = second)) ->
  (ordered : BlockBefore name key world error value nameEq keyEq trace first second firstWindow secondWindow) ->
  (covered : LifecycleActorsCovered [first, second] trace) ->
  decomposedBlock (twoWindowNominal firstWindow secondWindow distinct ordered covered) first Here = firstWindow
twoWindowSelectHead _ _ _ _ _ = Refl

||| Canonical second membership reduces to its native window by construction.
export
0 twoWindowSelectSecond :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {first, second : name} ->
  {initial, finalState : SystemState name key value world error} ->
  {trace : Transitions initial finalState} ->
  (firstWindow : LocatedOpenEpisodeBlock name key world error value nameEq keyEq first trace) ->
  (secondWindow : LocatedOpenEpisodeBlock name key world error value nameEq keyEq second trace) ->
  (distinct : Not (first = second)) ->
  (ordered : BlockBefore name key world error value nameEq keyEq trace first second firstWindow secondWindow) ->
  (covered : LifecycleActorsCovered [first, second] trace) ->
  decomposedBlock (twoWindowNominal firstWindow secondWindow distinct ordered covered) second (There Here) = secondWindow
twoWindowSelectSecond _ _ _ _ _ = Refl

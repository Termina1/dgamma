module DGamma.L2R51NativeAlignment

import Builtin
import Prelude.Basics
import Prelude.Types
import Data.List
import Decidable.Equality
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.L2R30ReleaseRoutes
import DGamma.L2R35LeafSuffix

%default total
%unbound_implicits off

||| Follow the stored dictionaries through the checked release and leaf
||| spines, aligning the result to the original physical splice, with no
||| equality between independently selected native proof terms.
export
0 alignReleaseWithLives : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (ambient : world) -> (rows : Registry name key value world error) ->
  {0 initial, cut, end3, end4, end5 : SystemState name key value world error} ->
  {children : List name} -> {roots : List (name, Component key value world error)} ->
  (common : Transitions initial (MkSystemState ambient rows)) ->
  (0 beforeAligned : AlignedTransitions name key world error value ne ke common) ->
  (route : ReleaseRoute {name} {key} {world} {error} {value} ne ke ambient rows children roots cut) ->
  {0 firstActor, secondActor, thirdActor : name} ->
  (firstLife : EmptyLeafLife ne ke [firstActor] cut end3) ->
  (secondLife : EmptyLeafLife ne ke [secondActor] end3 end4) ->
  (thirdLife : EmptyLeafLife ne ke [thirdActor] end4 end5) ->
  AlignedTransitions name key world error value ne ke
    (appendTransitions (appendTransitions (appendTransitions (appendTransitions common (releaseRouteTrace route))
      (leafLifeTrace ne ke firstLife)) (leafLifeTrace ne ke secondLife)) (leafLifeTrace ne ke thirdLife))
alignReleaseWithLives {name} {key} {world} {error} {value} ne ke ambient rows common beforeAligned route firstLife secondLife thirdLife =
  glue (appendTransitions (appendTransitions (appendTransitions common (releaseRouteTrace route)) (leafLifeTrace ne ke firstLife)) (leafLifeTrace ne ke secondLife))
    (leafLifeTrace ne ke thirdLife)
    (glue (appendTransitions (appendTransitions common (releaseRouteTrace route)) (leafLifeTrace ne ke firstLife)) (leafLifeTrace ne ke secondLife)
      (glue (appendTransitions common (releaseRouteTrace route)) (leafLifeTrace ne ke firstLife)
        (glue common (releaseRouteTrace route) beforeAligned (releases route)) (lives firstLife)) (lives secondLife)) (lives thirdLife)
  where
    0 glue : {0 x, y, z : SystemState name key value world error} ->
      (left : Transitions x y) -> (right : Transitions y z) ->
      AlignedTransitions name key world error value ne ke left ->
      AlignedTransitions name key world error value ne ke right ->
      AlignedTransitions name key world error value ne ke (appendTransitions left right)
    glue NoTransitions right AlignedEnd alignedR = alignedR
    glue (MoreTransitions _ tail) right (AlignedStep action tag checked _ alignedL) alignedR =
      AlignedStep action tag checked (appendTransitions tail right) (glue tail right alignedL alignedR)
    0 insertions : {0 x, y : SystemState name key value world error} -> {listed : List (name, Component key value world error)} ->
      (run : RootRoute {name} {key} {world} {error} {value} ne ke listed x y) ->
      AlignedTransitions name key world error value ne ke (rootRouteTrace run)
    insertions RootsDone = AlignedEnd
    insertions (RootStep n comp checked rest) = AlignedStep (OInsert n Root comp) OInsertTag checked (rootRouteTrace rest) (insertions rest)
    0 releases : {cells : Registry name key value world error} -> {0 y : SystemState name key value world error} ->
      {removed : List name} -> {listed : List (name, Component key value world error)} ->
      (run : ReleaseRoute {name} {key} {world} {error} {value} ne ke ambient cells removed listed y) ->
      AlignedTransitions name key world error value ne ke (releaseRouteTrace run)
    releases (ReleasesDone rest) = insertions rest
    releases (ReleaseStep n checked rest) = AlignedStep (ORemove n) ORemoveTag checked (releaseRouteTrace rest) (releases rest)
    0 lives : {0 x, y : SystemState name key value world error} -> {0 actors : List name} ->
      (run : EmptyLeafLife {name} {key} {world} {error} {value} ne ke actors x y) ->
      AlignedTransitions name key world error value ne ke (leafLifeTrace ne ke run)
    lives LeafLifeDone = AlignedEnd
    lives (LeafLifeThen n begins finishes rest) = AlignedStep (LBegin n) LBeginTag begins _
      (AlignedStep (LAdvance n) LFinishTag finishes (leafLifeTrace ne ke rest) (lives rest))

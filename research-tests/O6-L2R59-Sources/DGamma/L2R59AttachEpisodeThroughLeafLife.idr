module DGamma.L2R59AttachEpisodeThroughLeafLife

import Data.DPair
import Data.List
import Data.List.Elem
import Decidable.Equality
import DGamma.Coeffects
import DGamma.Calculus
import DGamma.Metatheory
import DGamma.CP3
import DGamma.L2R33LeafBlocks
import DGamma.L2R35LeafSuffix
import DGamma.L2R39ExtendedWindow
import DGamma.L2R39LeafBlock
import DGamma.L2R47Order
import DGamma.L2R57ExtendedCut
import DGamma.L2R59ForeignSupportedStep

%default total
%unbound_implicits off

||| Produce the prolonged physical block and exact old through-cut when
||| each actual Begin/Finish pair is foreign to its owner. The production
||| final activity field follows by stepping the checked actions; it is
||| not an input. An attached core and ordered root bundle remain intact.
export
0 attachEpisodeThroughLeafLife : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (actor : name) ->
  {0 first, cut, end : SystemState name key value world error} -> {0 past : Transitions first cut} ->
  (old : LocatedOpenEpisodeBlock name key world error value ne ke actor past) -> {0 roster : List name} ->
  (0 outside : Not (Elem actor roster)) -> (life : EmptyLeafLife ne ke roster cut end) ->
  (extended : LocatedOpenEpisodeBlock name key world error value ne ke actor
    (appendTransitions past (leafLifeTrace ne ke life)) **
    windowThroughCut {first = first} {end = end} {whole = appendTransitions past (leafLifeTrace ne ke life)} extended =
    windowThroughCut {first = first} {end = cut} {whole = past} old)
attachEpisodeThroughLeafLife {name} {key} {world} {error} {value} ne ke actor {first} {cut} {end} {past} old outside life =
  (extendLocatedWindow old suffix Refl clear live ** extendedWindowThroughCut old suffix Refl clear live)
  where
    0 keeps : {0 start, finish : SystemState name key value world error} -> {0 actors : List name} ->
      (0 foreign : Not (Elem actor actors)) -> (trail : EmptyLeafLife ne ke actors start finish) ->
      supportedActiveAt @{ne} actor finish = supportedActiveAt @{ne} actor start
    keeps foreign LeafLifeDone = Refl
    keeps {start} foreign (LeafLifeThen {later} {opened} {finished} who began closed rest) =
      trans (keeps (\present => foreign (There present)) rest)
        (trans (checkedForeignKeepsActivity ne ke actor (LAdvance who) differs opened finished LFinishTag closed)
          (checkedForeignKeepsActivity ne ke actor (LBegin who) differs start opened LBeginTag began))
      where
        0 differs : Not (actor = who)
        differs same = foreign (replace {p = \selected => Elem selected (who :: later)} (sym same) Here)

    0 suffix : Transitions cut end
    suffix = leafLifeTrace ne ke life

    0 clear : NoLifecycleBy actor suffix
    clear = noOutsideLeafLife ne ke actor outside life

    0 live : supportedActiveAt @{ne} actor end = True
    live = trans (keeps outside life) (blockActiveAtFinal old)

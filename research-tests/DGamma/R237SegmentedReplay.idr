module DGamma.R237SegmentedReplay

import DGamma.Calculus
import DGamma.CP3
import DGamma.Metatheory
import DGamma.R222MacroOccurrence
import DGamma.R222SerialCheckedReplay
import Data.List
import Data.Maybe
import Decidable.Equality

%default total
%unbound_implicits off

||| The complete executable request source includes the selected Begin.
public export
r237CompleteBlock : {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {owner : name} ->
  {0 first, end : SystemState name key value world error} -> {0 run : Transitions first end} ->
  (window : LocatedOpenEpisodeBlock name key world error value nameEq keyEq owner run) ->
  Transitions (blockPreStart window) (blockEnd window)
r237CompleteBlock window = MoreTransitions (beginTransition (blockOpening window)) (blockBody window)

module DGamma.R251SerialWindow

import DGamma.Calculus
import DGamma.CP3
import DGamma.Metatheory
import DGamma.R251SerialEpisode
import DGamma.R251SerialTiling
import DGamma.R251SerialJoin
import Data.List.Elem
import Decidable.Equality

%default total
%unbound_implicits off

||| Read one full located block from the actual serial spine. Only the
||| association of the split changes as the cursor crosses earlier tiles.
public export
0 r251SerialWindow :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {order : List name} ->
  {initial, cursor, final : SystemState name key value world error} ->
  {leading : Transitions initial cursor} -> {remaining : Transitions cursor final} ->
  (tiles : R251SerialTiling nameEq keyEq order leading remaining) ->
  (global : Transitions initial final) ->
  (0 exact : appendTransitions leading remaining = global) ->
  (actor : name) -> Elem actor order ->
  LocatedOpenEpisodeBlock name key world error value nameEq keyEq actor global
r251SerialWindow (R251SerialNext leading episode gap tail noEarlier noLater active rest)
  global exact _ Here =
    MkLocatedOpenEpisodeBlock _ (episodeOpenState episode) (episodeEndState episode)
      leading (episodeBegin episode) (episodeBody episode) (episodeInstalled episode)
      (episodeOwned episode) (appendTransitions gap tail) noEarlier noLater active exact
r251SerialWindow (R251SerialNext leading episode gap tail noEarlier noLater active rest)
  global exact actor (There member) =
    r251SerialWindow rest global (trans (r251SerialJoin leading episode gap tail) exact) actor member

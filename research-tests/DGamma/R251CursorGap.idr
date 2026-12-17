module DGamma.R251CursorGap

import DGamma.Calculus
import DGamma.CP3
import DGamma.Metatheory
import DGamma.R251SerialEpisode
import DGamma.R251SerialTiling
import DGamma.R251SerialJoin
import DGamma.R251SerialWindow
import DGamma.R251SerialGap
import DGamma.R251ComposeSerialGap
import DGamma.R251EmptySerialGap
import Data.List.Elem
import Decidable.Equality

%default total
%unbound_implicits off

||| Follow successor tiles from the cursor to the selected opening. Every
||| intervening opening, body and gap stays in the produced native segment.
public export
0 r251CursorGap :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {order : List name} ->
  {initial, cursor, final : SystemState name key value world error} ->
  {leading : Transitions initial cursor} -> {remaining : Transitions cursor final} ->
  (tiles : R251SerialTiling nameEq keyEq order leading remaining) ->
  (global : Transitions initial final) ->
  (0 exact : appendTransitions leading remaining = global) ->
  (actor : name) -> (member : Elem actor order) ->
  R251SerialGap name key world error value leading
    (traceBeforeBlock (r251SerialWindow tiles global exact actor member))
r251CursorGap (R251SerialNext leading episode gap tail noEarlier noLater active rest)
  global exact _ Here = r251EmptySerialGap leading
r251CursorGap (R251SerialNext leading episode gap tail noEarlier noLater active rest)
  global exact actor (There member) =
    r251ComposeSerialGap leading
      (R251Gap (appendTransitions (MoreTransitions (beginTransition (episodeBegin episode)) (episodeBody episode)) gap)
        (sym (appendTransitionsAssociative leading
          (MoreTransitions (beginTransition (episodeBegin episode)) (episodeBody episode)) gap)))
      (r251CursorGap rest global (trans (r251SerialJoin leading episode gap tail) exact) actor member)

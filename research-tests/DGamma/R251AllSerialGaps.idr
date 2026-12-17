module DGamma.R251AllSerialGaps

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.Metatheory
import DGamma.R251SerialEpisode
import DGamma.R251SerialTiling
import DGamma.R251SerialJoin
import DGamma.R251SerialWindow
import DGamma.R251SerialGap
import DGamma.R251ComposeSerialGap
import DGamma.R251CursorGap
import DGamma.R251BeforeMembers
import Data.List.Elem
import Decidable.Equality

%default total
%unbound_implicits off

||| All-pairs gap fold. At the left tile, start with its owned gap to the
||| next cursor and fold forward across the intervening tiles. No numeric
||| comparison of independent projected windows manufactures a gap.
public export
0 r251AllSerialGaps :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {order : List name} ->
  {initial, cursor, final : SystemState name key value world error} ->
  {leading : Transitions initial cursor} -> {remaining : Transitions cursor final} ->
  (tiles : R251SerialTiling nameEq keyEq order leading remaining) ->
  (global : Transitions initial final) ->
  (0 exact : appendTransitions leading remaining = global) ->
  UniqueKeys order ->
  (earlier, later : name) -> (early : Elem earlier order) -> (late : Elem later order) ->
  BeforeIn earlier later order ->
  R251SerialGap name key world error value
    (prefixThroughBlock (r251SerialWindow tiles global exact earlier early))
    (traceBeforeBlock (r251SerialWindow tiles global exact later late))
r251AllSerialGaps (R251SerialNext leading episode gap tail noEarlier noLater active rest)
  global exact (UniqueCons absent unique) _ later Here (There late) (BeforeHere _) =
    r251ComposeSerialGap
      (appendTransitions (appendTransitions leading
        (MoreTransitions (beginTransition (episodeBegin episode)) NoTransitions)) (episodeBody episode))
      (R251Gap gap (cong (\part => appendTransitions part gap)
        (appendTransitionsAssociative leading (MoreTransitions (beginTransition (episodeBegin episode)) NoTransitions)
          (episodeBody episode))))
      (r251CursorGap rest global (trans (r251SerialJoin leading episode gap tail) exact) later late)
r251AllSerialGaps (R251SerialNext leading episode gap tail noEarlier noLater active rest)
  global exact (UniqueCons absent unique) earlier later (There early) (There late) (BeforeThere ordered) =
    r251AllSerialGaps rest global (trans (r251SerialJoin leading episode gap tail) exact) unique earlier later early late ordered
r251AllSerialGaps _ _ _ (UniqueCons absent _) _ _ (There early) _ (BeforeHere _) = void (absent early)
r251AllSerialGaps _ _ _ (UniqueCons absent _) _ _ Here Here (BeforeHere right) = void (absent right)
r251AllSerialGaps _ _ _ (UniqueCons absent _) _ _ Here _ (BeforeThere ordered) =
  void (absent (fst (r251BeforeMembers ordered)))
r251AllSerialGaps _ _ _ (UniqueCons absent _) _ _ (There _) Here (BeforeThere ordered) =
  void (absent (snd (r251BeforeMembers ordered)))

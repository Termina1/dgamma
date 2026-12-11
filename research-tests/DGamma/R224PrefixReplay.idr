module DGamma.R224PrefixReplay

import DGamma.CP3
import DGamma.Calculus
import DGamma.Metatheory
import DGamma.Core
import DGamma.Coeffects
import DGamma.CP5O19SurfaceSpike
import DGamma.R222MacroOccurrence
import DGamma.R222SerialCheckedReplay
import DGamma.R222SerialReplayR214
import Data.List
import Data.Nat
import Data.Maybe
import Decidable.Equality

%default total
%unbound_implicits off

||| Three actually evaluated adjacent slices anchored to the literal input
||| anchor. Neither the cut states nor the suffix trace are borrowed.
public export
record LiteralPrefixReplay
  (name, key, world, error : Type) (value : key -> Type)
  (nameEq : DecEq name) (keyEq : DecEq key)
  {initial, cut : SystemState name key value world error}
  (anchor : Transitions initial cut)
  (firstWord, secondWord, suffixWord : List (Action name key value world error)) where
  constructor MkLiteralPrefixReplay
  replayFirst : MacroAlignedReplay name key world error value nameEq keyEq cut firstWord
  replaySecond : MacroAlignedReplay name key world error value nameEq keyEq (alignedReplayEnd replayFirst) secondWord
  replaySuffix : MacroAlignedReplay name key world error value nameEq keyEq (alignedReplayEnd replaySecond) suffixWord

||| Start *at* the old cut. Each next call gets the actual reached state;
||| no anchor edge is interpreted or compared by proof equality.
export
replayAfterLiteralPrefix :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  {initial : SystemState name key value world error} -> (cut : SystemState name key value world error) ->
  (anchor : Transitions initial cut) -> (firstWord, secondWord, suffixWord : List (Action name key value world error)) ->
  Maybe (LiteralPrefixReplay name key world error value nameEq keyEq anchor firstWord secondWord suffixWord)
replayAfterLiteralPrefix nameEq keyEq cut anchor firstWord secondWord suffixWord =
  case macroReplayRequestsAligned nameEq keyEq cut firstWord of
    Nothing => Nothing
    Just first => case macroReplayRequestsAligned nameEq keyEq (alignedReplayEnd first) secondWord of
      Nothing => Nothing
      Just second => case macroReplayRequestsAligned nameEq keyEq (alignedReplayEnd second) suffixWord of
        Nothing => Nothing
        Just suffix => Just (MkLiteralPrefixReplay first second suffix)

||| Reattach the exact anchor. All remaining transitions belong to the
||| three observed successful evaluator calls, in order.
public export
literalPrefixReached :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {initial, cut : SystemState name key value world error} ->
  (anchor : Transitions initial cut) -> {firstWord, secondWord, suffixWord : List (Action name key value world error)} ->
  (reached : LiteralPrefixReplay name key world error value nameEq keyEq anchor firstWord secondWord suffixWord) ->
  Transitions initial (alignedReplayEnd (replaySuffix reached))
literalPrefixReached anchor reached = appendTransitions anchor
  (appendTransitions (alignedReplayTrace (replayFirst reached))
    (appendTransitions (alignedReplayTrace (replaySecond reached)) (alignedReplayTrace (replaySuffix reached))))

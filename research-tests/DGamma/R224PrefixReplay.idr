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

||| Three aligned adjacent slices anchored to the literal input anchor; they
||| are actual evaluator returns when returned by replayAfterLiteralPrefix.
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

||| Reattach the exact anchor and the record's three slices, in order. They
||| come from evaluator calls when returned by replayAfterLiteralPrefix.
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

||| Read only the original two adjacent source blocks and actual suffix.
||| Name transport affects the blocks (including the openings) but not the
||| suffix requests. Success is optional and supplies no semantic bundle.
export
replaySelectedCuts :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> {leftActor, rightActor : name} ->
  {initial, end : SystemState name key value world error} -> {source : Transitions initial end} ->
  (left : LocatedOpenEpisodeBlock name key world error value nameEq keyEq leftActor source) ->
  (right : LocatedOpenEpisodeBlock name key world error value nameEq keyEq rightActor source) ->
  (0 ordered : BlockBefore name key world error value nameEq keyEq source leftActor rightActor left right) ->
  (0 adjacent : transitionCount (betweenBlocks ordered) = 0) -> (names : NameBijection name) ->
  Maybe (LiteralPrefixReplay name key world error value nameEq keyEq (traceBeforeBlock left)
    (map (macroRenameAction (renameForward names)) (macroNativeWord (actorBlockTrace right)))
    (map (macroRenameAction (renameForward names)) (macroNativeWord (actorBlockTrace left)))
    (macroNativeWord (traceAfterBlock right)))
replaySelectedCuts nameEq keyEq left right ordered adjacent names =
  replayAfterLiteralPrefix nameEq keyEq (blockPreStart left) (traceBeforeBlock left)
    (map (macroRenameAction (renameForward names)) (macroNativeWord (MoreTransitions (beginTransition (blockOpening right)) (blockBody right))))
    (map (macroRenameAction (renameForward names)) (macroNativeWord (MoreTransitions (beginTransition (blockOpening left)) (blockBody left))))
    (macroNativeWord (traceAfterBlock right))

||| Widths of the actual native slices, not just lengths of requested words.
export
0 prefixReplayWidths :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {initial, cut : SystemState name key value world error} ->
  {anchor : Transitions initial cut} -> {firstWord, secondWord, suffixWord : List (Action name key value world error)} ->
  (reached : LiteralPrefixReplay name key world error value nameEq keyEq anchor firstWord secondWord suffixWord) ->
  (transitionCount (alignedReplayTrace (replayFirst reached)) = length firstWord,
   transitionCount (alignedReplayTrace (replaySecond reached)) = length secondWord,
   transitionCount (alignedReplayTrace (replaySuffix reached)) = length suffixWord)
prefixReplayWidths {name} {key} {world} {error} {value} {nameEq} {keyEq} reached =
  (width (replayFirst reached), width (replaySecond reached), width (replaySuffix reached))
  where
    0 count : {from, to : SystemState name key value world error} ->
      (trace : Transitions from to) -> transitionCount trace = length (macroNativeWord trace)
    count NoTransitions = Refl
    count (MoreTransitions (Fired _ _ _ _ _) tail) = cong S (count tail)

    0 width : {start : SystemState name key value world error} -> {word : List (Action name key value world error)} ->
      (slice : MacroAlignedReplay name key world error value nameEq keyEq start word) ->
      transitionCount (alignedReplayTrace slice) = length word
    width slice = trans (count (alignedReplayTrace slice)) (cong length (alignedReplayExactWord slice))

||| The first two reached widths are exactly the opposite original widths,
||| including openings. The rebuilt suffix has the original suffix width.
export
0 selectedReplayWidths :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {leftActor, rightActor : name} ->
  {initial, end : SystemState name key value world error} -> {source : Transitions initial end} ->
  (left : LocatedOpenEpisodeBlock name key world error value nameEq keyEq leftActor source) ->
  (right : LocatedOpenEpisodeBlock name key world error value nameEq keyEq rightActor source) ->
  (names : NameBijection name) ->
  (reached : LiteralPrefixReplay name key world error value nameEq keyEq (traceBeforeBlock left)
    (map (macroRenameAction (renameForward names)) (macroNativeWord (actorBlockTrace right)))
    (map (macroRenameAction (renameForward names)) (macroNativeWord (actorBlockTrace left)))
    (macroNativeWord (traceAfterBlock right))) ->
  (transitionCount (alignedReplayTrace (replayFirst reached)) = transitionCount (actorBlockTrace right),
   transitionCount (alignedReplayTrace (replaySecond reached)) = transitionCount (actorBlockTrace left),
   transitionCount (alignedReplayTrace (replaySuffix reached)) = transitionCount (traceAfterBlock right))
selectedReplayWidths {name} {key} {world} {error} {value} left right names reached =
  case prefixReplayWidths reached of
    (one, two, last) =>
      (trans one (mappedCount (actorBlockTrace right)), trans two (mappedCount (actorBlockTrace left)),
       trans last (wordCount (traceAfterBlock right)))
  where
    0 mappedCount : {from, to : SystemState name key value world error} -> (trace : Transitions from to) ->
      length (map (macroRenameAction (renameForward names)) (macroNativeWord trace)) = transitionCount trace
    mappedCount NoTransitions = Refl
    mappedCount (MoreTransitions (Fired _ _ _ _ _) tail) = cong S (mappedCount tail)

    0 wordCount : {from, to : SystemState name key value world error} -> (trace : Transitions from to) ->
      length (macroNativeWord trace) = transitionCount trace
    wordCount NoTransitions = Refl
    wordCount (MoreTransitions (Fired _ _ _ _ _) tail) = cong S (wordCount tail)

||| The suffix is re-evaluated, not reused: it has the same requested
||| action word by its owned check, not an asserted equality of proof spines.
export
0 prefixReplayExactWord :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {initial, cut : SystemState name key value world error} ->
  (anchor : Transitions initial cut) -> {firstWord, secondWord, suffixWord : List (Action name key value world error)} ->
  (reached : LiteralPrefixReplay name key world error value nameEq keyEq anchor firstWord secondWord suffixWord) ->
  macroNativeWord (literalPrefixReached anchor reached) = macroNativeWord anchor ++ (firstWord ++ (secondWord ++ suffixWord))
prefixReplayExactWord {name} {key} {world} {error} {value} anchor reached =
  trans (wordsAppend anchor (appendTransitions (alignedReplayTrace (replayFirst reached))
    (appendTransitions (alignedReplayTrace (replaySecond reached)) (alignedReplayTrace (replaySuffix reached)))))
    (cong (macroNativeWord anchor ++) (trans
      (wordsAppend (alignedReplayTrace (replayFirst reached))
        (appendTransitions (alignedReplayTrace (replaySecond reached)) (alignedReplayTrace (replaySuffix reached))))
      (cong2 (++) (alignedReplayExactWord (replayFirst reached)) (trans
        (wordsAppend (alignedReplayTrace (replaySecond reached)) (alignedReplayTrace (replaySuffix reached)))
        (cong2 (++) (alignedReplayExactWord (replaySecond reached)) (alignedReplayExactWord (replaySuffix reached)))))))
  where
    0 wordsAppend : {a, b, c : SystemState name key value world error} ->
      (xs : Transitions a b) -> (ys : Transitions b c) ->
      macroNativeWord (appendTransitions xs ys) = macroNativeWord xs ++ macroNativeWord ys
    wordsAppend NoTransitions ys = Refl
    wordsAppend (MoreTransitions (Fired _ _ action _ _) rest) ys = cong (action ::) (wordsAppend rest ys)

||| Stitch alignment of the actual same-dictionary transition spines.
export
0 appendPrefixAlignment :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {a, b, c : SystemState name key value world error} ->
  {left : Transitions a b} -> {right : Transitions b c} ->
  AlignedTransitions name key world error value nameEq keyEq left ->
  AlignedTransitions name key world error value nameEq keyEq right ->
  AlignedTransitions name key world error value nameEq keyEq (appendTransitions left right)
appendPrefixAlignment AlignedEnd next = next
appendPrefixAlignment {right} (AlignedStep action tag checked rest tail) next =
  AlignedStep action tag checked (appendTransitions rest right) (appendPrefixAlignment tail next)

export
0 prefixReplayAlignment :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {initial, cut : SystemState name key value world error} ->
  (anchor : Transitions initial cut) -> {firstWord, secondWord, suffixWord : List (Action name key value world error)} ->
  AlignedTransitions name key world error value nameEq keyEq anchor ->
  (reached : LiteralPrefixReplay name key world error value nameEq keyEq anchor firstWord secondWord suffixWord) ->
  AlignedTransitions name key world error value nameEq keyEq (literalPrefixReached anchor reached)
prefixReplayAlignment anchor old reached = appendPrefixAlignment old
  (appendPrefixAlignment (alignedReplayDictionaries (replayFirst reached))
    (appendPrefixAlignment (alignedReplayDictionaries (replaySecond reached)) (alignedReplayDictionaries (replaySuffix reached))))

||| Old-prefix alignment comes from the actual source decomposition, never
||| from a second evaluation of that word or a supplied BA reference.
export
0 selectedReplayAlignment :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {leftActor, rightActor : name} ->
  {initial, end : SystemState name key value world error} -> {source : Transitions initial end} ->
  (left : LocatedOpenEpisodeBlock name key world error value nameEq keyEq leftActor source) ->
  (right : LocatedOpenEpisodeBlock name key world error value nameEq keyEq rightActor source) ->
  (names : NameBijection name) -> AlignedTransitions name key world error value nameEq keyEq source ->
  (reached : LiteralPrefixReplay name key world error value nameEq keyEq (traceBeforeBlock left)
    (map (macroRenameAction (renameForward names)) (macroNativeWord (actorBlockTrace right)))
    (map (macroRenameAction (renameForward names)) (macroNativeWord (actorBlockTrace left)))
    (macroNativeWord (traceAfterBlock right))) ->
  AlignedTransitions name key world error value nameEq keyEq (literalPrefixReached (traceBeforeBlock left) reached)
selectedReplayAlignment {name} {key} {world} {error} {value} {nameEq} {keyEq} left right names old reached =
  prefixReplayAlignment (traceBeforeBlock left)
    (fst (alignedAppendSplit (traceBeforeBlock left)
      (MoreTransitions (beginTransition (blockOpening left)) (appendTransitions (blockBody left) (traceAfterBlock left)))
      (replace {p = AlignedTransitions name key world error value nameEq keyEq} (sym (blockDecomposition left)) old))) reached

module DGamma.R291RosterPaperAtHit

import Data.List
import Data.List.Quantifiers
import Data.Nat
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.Metatheory
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5O19SurfaceSpike
import DGamma.R264EqualWidthSuffix
import DGamma.R288OriginalPaperAt

%default total
%unbound_implicits off

||| Look up one bounded slot in the actual serial paper prefix. On the
||| same original tape, the queried hit's own suffix fixes its head.
||| No equality between occurrence witnesses is needed.
public export
0 r291RosterPaperAtHit :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {owner : name} ->
  {initial, final : SystemState name key value world error} -> {source : Transitions initial final} ->
  (block : LocatedOpenEpisodeBlock name key world error value nameEq keyEq owner source) ->
  (spent, offset : Nat) -> LT offset spent ->
  All (R288OriginalPaperAt block) (iterateN spent S (transitionCount (traceBeforeBlock block))) ->
  {request : Action name key value world error} -> (hit : LocatedActionOccurrence request source) ->
  transitionCount (traceBeforeBlock block) + offset = locatedActionOrdinal hit ->
  PaperActivationStep (locatedTransition hit)
r291RosterPaperAtHit {name} {key} {world} {error} {value} {final} block spent offset inside roster hit hitAt =
  compare (lookupSlot spent (transitionCount (traceBeforeBlock block)) offset inside roster)
  where
    0 lookupSlot : (width, start, slot : Nat) -> LT slot width ->
      All (R288OriginalPaperAt block) (iterateN width S start) -> R288OriginalPaperAt block (start + slot)
    lookupSlot (S _) start Z (LTESucc _) (head :: _) =
      replace {p = R288OriginalPaperAt block} (sym (plusZeroRightNeutral start)) head
    lookupSlot (S width) start (S slot) (LTESucc bound) (_ :: tail) =
      replace {p = R288OriginalPaperAt block} (plusSuccRightSucc start slot)
        (lookupSlot width (S start) slot bound tail)

    0 compare : R288OriginalPaperAt block (transitionCount (traceBeforeBlock block) + offset) ->
      PaperActivationStep (locatedTransition hit)
    compare (_ ** paperHit ** (at, _, paper, _)) = sameHead (locatedTransition paperHit) (afterActionOccurrence paperHit) paper
      (r264EqualWidthSuffix (beforeActionOccurrence paperHit)
        (MoreTransitions (locatedTransition paperHit) (afterActionOccurrence paperHit))
        (beforeActionOccurrence hit) (MoreTransitions (locatedTransition hit) (afterActionOccurrence hit))
        (trans (actionOccurrenceDecomposition paperHit) (sym (actionOccurrenceDecomposition hit))) (trans at hitAt))
      where
        0 sameHead : {a, b : SystemState name key value world error} ->
          (edge : Transition a b) -> (tail : Transitions b final) -> PaperActivationStep edge ->
          the (cut : SystemState name key value world error ** Transitions cut final) (a ** MoreTransitions edge tail) =
            (actionBeforeState hit ** MoreTransitions (locatedTransition hit) (afterActionOccurrence hit)) ->
          PaperActivationStep (locatedTransition hit)
        sameHead _ _ paper Refl = paper

module DGamma.CP5L3R10ClosedWindowAt

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R7CheckedWord
import DGamma.CP5L3R10CutCheckedWord
import DGamma.CP5L3R10CloseCheckedTail
import DGamma.Metatheory
import Data.List
import Decidable.Equality

%default total
%unbound_implicits off

||| Validate one prescribed Begin-to-Unload window on an existing native word.
||| The input positions are only proposed sites: both rules, every installed
||| interior cut and the decomposition of the same original tape are checked.
public export
0 l3r10ClosedWindowAt :
  {nameEq : DecEq Nat} -> {keyEq : DecEq Void} ->
  {first, end : SystemState Nat Void (const Unit) Unit Void} ->
  {word : List (Action Nat Void (const Unit) Unit Void)} -> {tape : Transitions first end} ->
  (actor, beginAt, interiorSize : Nat) -> L3R7CheckedWord nameEq keyEq word tape ->
  Maybe (window : LocatedClosedEpisode Nat Void Unit Void (const Unit) nameEq keyEq actor tape **
    (transitionCount (traceBeforeOpening window) = beginAt,
      transitionCount (closedInside (locatedEpisode window)) = interiorSize))
l3r10ClosedWindowAt {nameEq} {keyEq} {first} {end} {tape} actor beginAt interiorSize checked =
  case l3r10CutCheckedWord beginAt checked of
    Nothing => Nothing
    Just (cut ** (earlier ** (remainder ** (earlierWord, remainderWord, count, split)))) =>
      inspect earlier remainderWord count split
  where
    0 inspect : {cut : SystemState Nat Void (const Unit) Unit Void} ->
      {ops : List (Action Nat Void (const Unit) Unit Void)} -> {remainder : Transitions cut end} ->
      (earlier : Transitions first cut) -> L3R7CheckedWord nameEq keyEq ops remainder ->
      (0 count : transitionCount earlier = beginAt) ->
      (0 split : appendTransitions earlier remainder = tape) ->
      Maybe (window : LocatedClosedEpisode Nat Void Unit Void (const Unit) nameEq keyEq actor tape **
        (transitionCount (traceBeforeOpening window) = beginAt,
          transitionCount (closedInside (locatedEpisode window)) = interiorSize))
    inspect {cut} earlier
      (L3R7CheckedNext {middle = opened} (LBegin owner) LBeginTag equation tailWord tail checkedTail)
      count split = case decEq @{nameEq} owner actor of
        No _ => Nothing
        Yes Refl => case l3r10CloseCheckedTail actor interiorSize checkedTail of
          Nothing => Nothing
          Just (lastInstalled ** (afterClose ** (interior ** (closing ** (later ** (installed, insideCount, insideSplit)))))) =>
            Just (MkLocatedClosedEpisode cut afterClose earlier
              (MkClosedEpisode opened lastInstalled (MkBeginStep equation) interior installed closing) later
              (trans (cong (\remaining => appendTransitions earlier
                  (MoreTransitions (Fired nameEq keyEq (LBegin owner) LBeginTag equation) remaining))
                (trans (appendTransitionsAssociative interior
                  (MoreTransitions (unloadTransition closing) NoTransitions) later) insideSplit)) split)
              ** (count, insideCount))
    inspect earlier remainderWord count split = Nothing

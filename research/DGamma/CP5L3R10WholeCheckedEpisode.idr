module DGamma.CP5L3R10WholeCheckedEpisode

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R7CheckedWord
import DGamma.CP5L3R10CloseCheckedTail
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| Interpret one whole, already cut source segment as the selected episode.
||| Unlike a separately located window, this shares the exact two cut states
||| used by the deletion witness. The trailing trace must be empty.
public export
0 l3r10WholeCheckedEpisode :
  {nameEq : DecEq Nat} -> {keyEq : DecEq Void} ->
  {first, end : SystemState Nat Void (const Unit) Unit Void} ->
  {word : List (Action Nat Void (const Unit) Unit Void)} -> {tape : Transitions first end} ->
  (actor, insideSize : Nat) -> L3R7CheckedWord nameEq keyEq word tape ->
  Maybe (episode : ClosedEpisode Nat Void Unit Void (const Unit) nameEq keyEq actor first end **
    (transitionCount (closedInside episode) = insideSize,
      MoreTransitions (beginTransition (closedOpening episode)) (closedTransitions episode) = tape))
l3r10WholeCheckedEpisode {nameEq} {keyEq} actor insideSize
  (L3R7CheckedNext {middle = opened} (LBegin owner) LBeginTag equation tailOps tail checkedTail) =
  case decEq @{nameEq} owner actor of
    No _ => Nothing
    Yes Refl => case l3r10CloseCheckedTail actor insideSize checkedTail of
      Nothing => Nothing
      Just (lastInstalled ** (_ ** (interior ** (closing ** (NoTransitions ** (installed, count, split)))))) =>
        Just (MkClosedEpisode opened lastInstalled (MkBeginStep equation) interior installed closing **
          (count, cong (MoreTransitions (Fired nameEq keyEq (LBegin actor) LBeginTag equation)) split))
      Just _ => Nothing
l3r10WholeCheckedEpisode actor insideSize checked = Nothing

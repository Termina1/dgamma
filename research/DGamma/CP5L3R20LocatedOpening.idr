module DGamma.CP5L3R20LocatedOpening

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5L3R15Cursor
import DGamma.CP5L3R17LocateCursorHead
import DGamma.CP5L3R20NativeOpening
import Decidable.Equality

%default total
%unbound_implicits off

||| Read back the successful Begin as a located production occurrence,
||| including its exact source cut on the actual original tape.
public export
0 l3r20LocatedOpening :
  {nameEq : DecEq Nat} -> {keyEq : DecEq Void} ->
  {ops : List (Action Nat Void (const Unit) Unit Void)} ->
  {end : SystemState Nat Void (const Unit) Unit Void} ->
  {origin : L3R15Cursor nameEq keyEq ops end} -> {owner, birth, opening, episode : Nat} ->
  (observed : L3R20NativeOpening origin owner birth opening episode) ->
  (occurrence : LocatedActionOccurrence (LBegin owner) (cutTape origin) **
    (locatedActionOrdinal occurrence = opening, actionBeforeState occurrence = cutState (beforeCut observed)))
l3r20LocatedOpening observed = l3r17LocateCursorHead (beforeCut observed) (openingPrefix observed)

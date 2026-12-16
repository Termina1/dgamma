module DGamma.CP5L3R15RetireLater

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5L3R7CheckedWord
import DGamma.CP5L3R15Cursor
import Decidable.Equality
import DGamma.CP5L3R14RecoveryActor
import DGamma.CP5L3R14RecoveryActorSound
import DGamma.CP5L3R15CursorTag
import DGamma.CP5L3R15PopCursor
import DGamma.Metatheory

%default total
%unbound_implicits off

||| A tag-sensitive exclusion at each skipped native edge. In particular,
||| an LAdvance with a Divert/Raise outcome cannot use this constructor.
public export
0 l3r15RetireLater : {nameEq : DecEq Nat} -> {keyEq : DecEq Void} ->
  {action : Action Nat Void (const Unit) Unit Void} ->
  {word : List (Action Nat Void (const Unit) Unit Void)} ->
  {end : SystemState Nat Void (const Unit) Unit Void} -> (parent, child : Nat) ->
  (cursor : L3R15Cursor nameEq keyEq (action :: word) end) ->
  l3r14RecoveryActor action (l3r15CursorTag cursor) = Nothing ->
  ChildRetiresBeforeRecovery parent child (cutTape (l3r15PopCursor cursor)) ->
  ChildRetiresBeforeRecovery parent child (cutTape cursor)
l3r15RetireLater {nameEq} {keyEq} parent child
  (MkL3R15Cursor before _ (L3R7CheckedNext {middle} action tag checked _ tail _)) excluded rest =
    ChildRetiresLater (Fired {before} {afterState = middle} nameEq keyEq action tag checked) tail
      (\recovery => nothingIsNotJust (trans (sym excluded)
        (l3r14RecoveryActorSound (Fired {before} {afterState = middle} nameEq keyEq action tag checked) recovery))) rest

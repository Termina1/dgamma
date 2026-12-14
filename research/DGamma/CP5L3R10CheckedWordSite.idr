module DGamma.CP5L3R10CheckedWordSite

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP5L3R7CheckedWord
import DGamma.CP5RawClosingRankSpike
import DGamma.CP5L3R10WordSite
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| Reify a native readback at one later-consumed position into a structural
||| witness in that native tape's checked word.
public export
0 l3r10CheckedWordSite :
  {nameEq : DecEq Nat} -> {keyEq : DecEq Void} ->
  {first, end : SystemState Nat Void (const Unit) Unit Void} ->
  {ops : List (Action Nat Void (const Unit) Unit Void)} -> {tape : Transitions first end} ->
  L3R7CheckedWord nameEq keyEq ops tape ->
  (site : Nat) -> (action : Action Nat Void (const Unit) Unit Void) ->
  (0 observed : rawClosingActionAt Nat Void Unit Void (const Unit) site tape = Just action) ->
  L3R10WordSite site ops action
l3r10CheckedWordSite L3R7CheckedEnd site action observed = case observed of Refl impossible
l3r10CheckedWordSite (L3R7CheckedNext native tag checked ops tail word) Z action observed =
  replace {p = L3R10WordSite Z (native :: ops)} (justInjective observed) L3R10WordHead
l3r10CheckedWordSite (L3R7CheckedNext native tag checked ops tail word) (S site) action observed =
  L3R10WordTail (l3r10CheckedWordSite word site action observed)

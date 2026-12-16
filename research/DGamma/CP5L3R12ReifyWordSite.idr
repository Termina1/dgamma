module DGamma.CP5L3R12ReifyWordSite

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5L3R7CheckedWord
import DGamma.CP5L3R10WordSite
import Decidable.Equality

%default total
%unbound_implicits off

||| Reify the particular physical site, not a search for another equal action.
||| CP3's closing certificate only needs the ActionOccurs projection.
public export
0 l3r12ReifyWordSite :
  {nameEq : DecEq Nat} -> {keyEq : DecEq Void} ->
  {first, end : SystemState Nat Void (const Unit) Unit Void} ->
  {word : List (Action Nat Void (const Unit) Unit Void)} ->
  {tape : Transitions first end} -> {site : Nat} ->
  {selected : Action Nat Void (const Unit) Unit Void} ->
  L3R7CheckedWord nameEq keyEq word tape -> L3R10WordSite site word selected ->
  ActionOccurs selected tape
l3r12ReifyWordSite {nameEq} {keyEq}
  (L3R7CheckedNext {before} {middle} action tag checked later tail nativeTail) L3R10WordHead =
    ActionOccursHere (Fired {before} {afterState = middle} nameEq keyEq action tag checked) tail Refl
l3r12ReifyWordSite {nameEq} {keyEq}
  (L3R7CheckedNext {before} {middle} action tag checked later tail nativeTail) (L3R10WordTail site) =
    ActionOccursLater (Fired {before} {afterState = middle} nameEq keyEq action tag checked) tail
      (l3r12ReifyWordSite nativeTail site)

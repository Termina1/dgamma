module DGamma.CP5L3R21LocateWordSite

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5L3R7CheckedWord
import DGamma.CP5L3R10WordSite
import Decidable.Equality

%default total
%unbound_implicits off

||| Lift an exact word position to the located native action, preserving
||| the ordinal and the actual source/tail split rather than searching by name.
public export
0 l3r21LocateWordSite :
  {nameEq : DecEq Nat} -> {keyEq : DecEq Void} ->
  {first, end : SystemState Nat Void (const Unit) Unit Void} ->
  {word : List (Action Nat Void (const Unit) Unit Void)} ->
  {tape : Transitions first end} -> {site : Nat} -> {action : Action Nat Void (const Unit) Unit Void} ->
  L3R7CheckedWord nameEq keyEq word tape -> L3R10WordSite site word action ->
  (located : LocatedActionOccurrence action tape ** locatedActionOrdinal located = site)
l3r21LocateWordSite {nameEq} {keyEq}
  (L3R7CheckedNext {before} {middle} action tag checked _ tail _) L3R10WordHead =
    (MkLocatedActionOccurrence before middle NoTransitions (Fired nameEq keyEq action tag checked) tail Refl Refl ** Refl)
l3r21LocateWordSite {nameEq} {keyEq}
  (L3R7CheckedNext {before} action tag checked _ _ native) (L3R10WordTail site) =
    case l3r21LocateWordSite native site of
      (MkLocatedActionOccurrence source destination earlier edge later occurs split ** ordinal) =>
        (MkLocatedActionOccurrence source destination
          (MoreTransitions (Fired nameEq keyEq action tag checked) earlier) edge later occurs
          (cong (MoreTransitions (Fired nameEq keyEq action tag checked)) split) ** cong S ordinal)

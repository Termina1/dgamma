module DGamma.CP5L3R10LocateCheckedWordSite

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R7CheckedWord
import DGamma.CP5L3R10WordSite
import Decidable.Equality

%default total
%unbound_implicits off

||| Lift one exact physical word site into the already checked native tape,
||| including its real source, target, transition and dependent split.
public export
0 l3r10LocateCheckedWordSite :
  {nameEq : DecEq Nat} -> {keyEq : DecEq Void} ->
  {first, end : SystemState Nat Void (const Unit) Unit Void} ->
  {ops : List (Action Nat Void (const Unit) Unit Void)} -> {tape : Transitions first end} ->
  {site : Nat} -> {action : Action Nat Void (const Unit) Unit Void} ->
  L3R7CheckedWord nameEq keyEq ops tape -> L3R10WordSite site ops action ->
  (occurred : LocatedActionOccurrence action tape ** locatedActionOrdinal occurred = site)
l3r10LocateCheckedWordSite L3R7CheckedEnd L3R10WordHead impossible
l3r10LocateCheckedWordSite L3R7CheckedEnd (L3R10WordTail _) impossible
l3r10LocateCheckedWordSite {nameEq} {keyEq} {first}
  (L3R7CheckedNext {middle} action tag checked ops tail word) L3R10WordHead =
  (MkLocatedActionOccurrence first middle NoTransitions (Fired nameEq keyEq action tag checked) tail Refl Refl ** Refl)
l3r10LocateCheckedWordSite {nameEq} {keyEq}
  (L3R7CheckedNext headOp tag checked ops tail word) (L3R10WordTail atTail) =
  case l3r10LocateCheckedWordSite word atTail of
    (MkLocatedActionOccurrence before afterState earlier event later actionExact split ** ordinal) =>
      (MkLocatedActionOccurrence before afterState
        (MoreTransitions (Fired nameEq keyEq headOp tag checked) earlier) event later actionExact
        (cong (MoreTransitions (Fired nameEq keyEq headOp tag checked)) split) ** cong S ordinal)

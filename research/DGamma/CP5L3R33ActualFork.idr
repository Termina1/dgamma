module DGamma.CP5L3R33ActualFork

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R7CheckedWord
import DGamma.CP5L3R7CheckedWordCapital
import DGamma.CP5L3R7FixtureKey
import DGamma.CP5L3R15Cursor
import DGamma.CP5L3R17CursorPrefix
import DGamma.CP5L3R21ResidentOwnOpening
import DGamma.CP5L3R21RetainedCursor
import DGamma.CP5L3R21RetainedReach
import DGamma.CP5L3R21RetainedWord
import DGamma.CP5L3R33AppendChecked
import DGamma.CP5L3R33ReadCheckedPrefix
import DGamma.CP5L3R33RetireBeforeBegin
import DGamma.CP5L3R33RetiredFork
import Data.List
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| Observe the existing cut and build a fork without reexecuting the prefix.
public export
0 l3r33ActualFork : L3R33RetiredFork (DPair.fst (DPair.snd (l3r21RetainedReach True)))
l3r33ActualFork = case l3r21ResidentOwnOpening True of
  (_ ** opening ** (scanned, _, _)) => fork opening scanned
  where
    0 fork : {ops : List (Action Nat Void (const Unit) Unit Void)} ->
      {end : SystemState Nat Void (const Unit) Unit Void} ->
      {left : Transitions (MkSystemState () emptyContext) end} ->
      {checkedLeft : L3R7CheckedWord (the (DecEq Nat) %search) (the (DecEq Void) %search) ops left} ->
      {site : Nat} -> {live : GenerationEnvironment Nat} ->
      (opening : L3R15Cursor (the (DecEq Nat) %search) (the (DecEq Void) %search) [LBegin 2, LAdvance 2] end) ->
      L3R17CursorPrefix (MkL3R15Cursor (MkSystemState () emptyContext) left checkedLeft) site live opening ->
      L3R33RetiredFork left
    fork (MkL3R15Cursor source _ native@(L3R7CheckedNext {middle} _ tag begins _ tail _)) scanned =
      case l3r33ReadCheckedPrefix scanned of
        (word ** prior ** (checkedPrefix, split)) =>
          case l3r33RetireBeforeBegin source middle tag begins
            (alignedTraceWellFormedEnd (the (DecEq Nat) %search) (the (DecEq Void) %search) prior
              (fst (l3r7CheckedWordCapital checkedPrefix)) Refl) of
            (retiredState ** retires) =>
              MkL3R33RetiredFork source word prior (MoreTransitions
                (Fired (the (DecEq Nat) %search) (the (DecEq Void) %search) (LBegin 2) tag begins) tail)
                checkedPrefix native split retiredState retires
                (appendTransitions prior (MoreTransitions
                  (Fired (the (DecEq Nat) %search) (the (DecEq Void) %search) (ORetire 2) ORetireTag retires) NoTransitions))
                Refl (l3r33AppendChecked checkedPrefix
                  (L3R7CheckedNext (ORetire 2) ORetireTag retires [] NoTransitions L3R7CheckedEnd))

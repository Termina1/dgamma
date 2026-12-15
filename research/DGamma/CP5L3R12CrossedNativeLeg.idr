module DGamma.CP5L3R12CrossedNativeLeg

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R7CheckedWord
import DGamma.CP5L3R7ExecuteWord
import DGamma.CP5L3R7FixtureComponents
import DGamma.CP5L3R7FixtureKey
import DGamma.CP5L3R7FixtureReach
import DGamma.CP5L3R7FixtureWord
import DGamma.CP5L3R12ComposeNativeSegment
import DGamma.CP5L3R12FixtureNativeSegments
import DGamma.CP5L3R12NativeDiscardSegment
import DGamma.CP5L3R12RawDiscardIndex
import Data.List
import Data.Maybe
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| Apply only the unary construction, with the original tape selected by
||| a symbolic side. The two exact interior native suffixes are joined.
public export
0 l3r12CrossedNativeLeg : (side : Bool) ->
  L3R12NativeDiscardSegment (the (DecEq Nat) %search) 0 emptyRegistrationIndex
    (DPair.fst (DPair.snd (l3r7FixtureReach side))) 19
    (l3r12RawDiscardIndex (the (DecEq Nat) %search) 19 0 emptyRegistrationIndex (l3r7FixtureWord side))
    (the (Transitions (DPair.fst (l3r7FixtureReach side)) (DPair.fst (l3r7FixtureReach side))) NoTransitions)
l3r12CrossedNativeLeg side =
  case l3r12FixtureNativeSegments side (DPair.snd (DPair.snd (l3r7FixtureReach side))) of
    (cut7 ** tail7 ** cut12 ** tail12 ** (rootSegment, innerSegment, tailSegment)) =>
      l3r12ComposeNativeSegment rootSegment (l3r12ComposeNativeSegment innerSegment tailSegment)

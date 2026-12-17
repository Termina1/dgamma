module DGamma.CP5L3R28RightCapital

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R7CheckedWord
import DGamma.CP5L3R7CheckedWordCapital
import DGamma.CP5L3R7FixtureKey
import DGamma.CP5L3R7FixtureWord
import DGamma.CP5L3R28RightReach
import DGamma.Metatheory
import Data.List
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| Exact dictionary alignment and component totality of all 21 actual
||| checked boundaries, including the two new removal boundaries.
public export
0 l3r28RightCapital :
  ( AlignedTransitions Nat Void Unit Void (const Unit) (the (DecEq Nat) %search) (the (DecEq Void) %search)
      (DPair.fst (DPair.snd l3r28RightReach)),
    TraceComponentsTotal (the (DecEq Nat) %search) (the (DecEq Void) %search) (DPair.fst (DPair.snd l3r28RightReach)))
l3r28RightCapital = l3r7CheckedWordCapital (DPair.snd (DPair.snd l3r28RightReach))

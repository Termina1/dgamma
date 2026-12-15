module DGamma.CP5L3R22R21Aligned

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R7CheckedWord
import DGamma.CP5L3R7CheckedWordCapital
import DGamma.CP5L3R7FixtureComponents
import DGamma.CP5L3R7FixtureKey
import DGamma.CP5L3R21RetainedReach
import DGamma.CP5L3R21RetainedWord
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| Use the checked word from each real R21 execution for both exact rule
||| dictionary alignment and Definition-69 component totality. This is not
||| trace independence or a canonical schedule certificate.
public export
0 l3r22R21Aligned : (side : Bool) ->
  ( AlignedTransitions Nat Void Unit Void (const Unit) (the (DecEq Nat) %search) (the (DecEq Void) %search)
      (DPair.fst (DPair.snd (l3r21RetainedReach side))),
    TraceComponentsTotal (the (DecEq Nat) %search) (the (DecEq Void) %search)
      (DPair.fst (DPair.snd (l3r21RetainedReach side))) )
l3r22R21Aligned side = l3r7CheckedWordCapital (DPair.snd (DPair.snd (l3r21RetainedReach side)))

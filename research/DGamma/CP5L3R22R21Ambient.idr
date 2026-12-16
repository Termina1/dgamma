module DGamma.CP5L3R22R21Ambient

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP5L3R7CheckedWord
import DGamma.CP5L3R7FixtureComponents
import DGamma.CP5L3R7FixtureKey
import DGamma.CP5L3R21RetainedReach
import DGamma.CP5L3R21RetainedWord

import Data.List
import Data.Maybe
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| Equality of the actual final ambient states of the two originals. Unit
||| has one inhabitant; this does not assert equality of any registry or table.
public export
0 l3r22R21Ambient : worldState (DPair.fst (l3r21RetainedReach False)) = worldState (DPair.fst (l3r21RetainedReach True))
l3r22R21Ambient = unit (worldState (DPair.fst (l3r21RetainedReach False))) (worldState (DPair.fst (l3r21RetainedReach True)))
  where
    0 unit : (a, b : Unit) -> a = b
    unit () () = Refl

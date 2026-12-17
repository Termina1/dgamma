module DGamma.CP5L3R21ResidentPoolCoverage

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R7CheckedWord
import DGamma.CP5L3R7FixtureComponents
import DGamma.CP5L3R7FixtureKey
import DGamma.CP5L3R11WordLiveEnvironment
import DGamma.CP5L3R14CrossedProtocol
import DGamma.CP5L3R15Cursor
import DGamma.CP5L3R17Birth
import DGamma.CP5L3R17GeneratedBirth
import DGamma.CP5L3R18BirthCandidate
import DGamma.CP5L3R18NativeBirthPath
import DGamma.CP5L3R21DemandReadback
import DGamma.CP5L3R21DemandStamps
import DGamma.CP5L3R21NativeBirth
import DGamma.CP5L3R21ResidentCandidate
import DGamma.CP5L3R21RetainedCursor
import DGamma.CP5L3R21RetainedReach
import DGamma.CP5L3R21RetainedWord
import DGamma.CP5L3R21RootZeroAnchor
import Data.List
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| Equality of the entire demand and candidate stamp rosters, not just
||| existence of the two indicated births. This is coverage on this pair;
||| it gives no completeness or uniqueness law for arbitrary input histories.
public export
0 l3r21ResidentPoolCoverage : (side : Bool) ->
  l3r21DemandStamps {name = Nat} {key = Void} {value = const Unit} {world = Unit} {error = Void}
    (the (DecEq Nat) %search) (l3r11WordLiveEnvironment (the (DecEq Nat) %search) 0 [] (l3r21RetainedWord side))
    (registry (DPair.fst (l3r21RetainedReach side))) =
  map (\candidate => MkRegistrationGeneration (actor candidate) (birthSite candidate)) [l3r21ResidentCandidate side]
l3r21ResidentPoolCoverage side = l3r21DemandReadback side

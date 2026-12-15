module DGamma.CP5L3R12CrossedExternalWord

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP5L3R7CheckedWord
import DGamma.CP5L3R7ExecuteWord
import DGamma.CP5L3R7FixtureComponents
import DGamma.CP5L3R7FixtureKey
import DGamma.CP5L3R7FixtureReach
import DGamma.CP5L3R7FixtureWord
import DGamma.CP5L3R12CertifyExternalRoster
import DGamma.CP5L3R12ExternalInputWord
import DGamma.CP5L3R12ExternalRosterReadback
import DGamma.CP5L3R12ObserveFalseExternalRoster
import DGamma.CP5L3R12ObserveTrueExternalRoster
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| Use two independently certified observation equalities, then build the
||| native witness at a symbolic side. Only the roster index is transported.
public export
0 l3r12CrossedExternalWord : (side : Bool) -> L3R12ExternalInputWord (the (DecEq Nat) %search) 0
  (DPair.fst (DPair.snd (l3r7FixtureReach side)))
  [(0, OInsert 0 Root (l3r7FixtureComponent 0)), (16, ORetire 0)]
l3r12CrossedExternalWord side =
  replace {p = L3R12ExternalInputWord (the (DecEq Nat) %search) 0 (DPair.fst (DPair.snd (l3r7FixtureReach side)))}
    (observed side) (l3r12CertifyExternalRoster (the (DecEq Nat) %search) 0 (DPair.fst (DPair.snd (l3r7FixtureReach side))))
  where
    0 observed : (order : Bool) ->
      l3r12ExternalRosterReadback (the (DecEq Nat) %search) 0 (DPair.fst (DPair.snd (l3r7FixtureReach order))) =
        [(0, OInsert 0 Root (l3r7FixtureComponent 0)), (16, ORetire 0)]
    observed False = l3r12ObserveFalseExternalRoster
    observed True = l3r12ObserveTrueExternalRoster

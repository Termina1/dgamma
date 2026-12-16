module DGamma.CP5L3R21ExternalWord

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP5L3R7CheckedWord
import DGamma.CP5L3R7ExecuteWord
import DGamma.CP5L3R7FixtureComponents
import DGamma.CP5L3R7FixtureKey
import DGamma.CP5L3R12CertifyExternalRoster
import DGamma.CP5L3R12ExternalHeadFlag
import DGamma.CP5L3R12ExternalInputWord
import DGamma.CP5L3R12ExternalRosterReadback
import DGamma.CP5L3R12RootControlFlag
import DGamma.CP5L3R21RetainedReach
import DGamma.CP5L3R21RetainedWord
import Data.List
import Data.Maybe
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| Read the identical ordered external inputs from each actual native tape.
public export
0 l3r21ExternalWord : (side : Bool) -> L3R12ExternalInputWord (the (DecEq Nat) %search) 0
  (DPair.fst (DPair.snd (l3r21RetainedReach side)))
  [(0, OInsert 0 Root (l3r7FixtureComponent 1)), (1, OInsert 4 Root (l3r7FixtureComponent 2))]
l3r21ExternalWord side =
  replace {p = L3R12ExternalInputWord (the (DecEq Nat) %search) 0 (DPair.fst (DPair.snd (l3r21RetainedReach side)))}
    (readback side) (l3r12CertifyExternalRoster (the (DecEq Nat) %search) 0 (DPair.fst (DPair.snd (l3r21RetainedReach side))))
  where
    0 readback : (order : Bool) ->
      l3r12ExternalRosterReadback (the (DecEq Nat) %search) 0 (DPair.fst (DPair.snd (l3r21RetainedReach order))) =
        [(0, OInsert 0 Root (l3r7FixtureComponent 1)), (1, OInsert 4 Root (l3r7FixtureComponent 2))]
    readback False = Refl
    readback True = Refl

module DGamma.CP5L3R14CrossedReduction

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5ConfluenceDeletionChainSpike
import DGamma.CP5L3R7CheckedWord
import DGamma.CP5L3R7FixtureKey
import DGamma.CP5L3R7FixtureReach
import DGamma.CP5L3R7FixtureWord
import DGamma.CP5L3R14CrossedPremises
import DGamma.CP5L3R14CrossedProtocol
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| Genuine O10/O11 on the exact original tape at the common protocol.
||| The discipline is a separate, unsupplied premise. No projected tape is
||| identified with this result, whose trace and history come from O10/O11.
public export
0 l3r14CrossedReduction : (side : Bool) ->
  RegistrationDiscipline l3r14CrossedProtocol (the (DecEq Nat) %search) (DPair.fst (DPair.snd (l3r7FixtureReach side))) ->
  ClosingFreeReduction Nat Void Unit Void (const Unit) l3r14CrossedProtocol
    (the (DecEq Nat) %search) (the (DecEq Void) %search) (DPair.fst (DPair.snd (l3r7FixtureReach side)))
l3r14CrossedReduction side discipline = deleteAllClosingEpisodesSpike
  (the (DecEq Nat) %search) (the (DecEq Void) %search) l3r14CrossedProtocol
  (DPair.fst (DPair.snd (l3r7FixtureReach side))) (l3r14CrossedPremises side discipline)

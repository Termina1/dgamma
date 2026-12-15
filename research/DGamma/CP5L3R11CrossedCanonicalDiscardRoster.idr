module DGamma.CP5L3R11CrossedCanonicalDiscardRoster

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5ConfluenceCanonicalSortSpike
import DGamma.CP5L3R7CheckedWord
import DGamma.CP5L3R7ExecuteWord
import DGamma.CP5L3R7FixtureComponents
import DGamma.CP5L3R7FixtureKey
import DGamma.CP5L3R7FixtureReach
import DGamma.CP5L3R7FixtureWord
import DGamma.CP5L3R9CrossedNoSupportedBirth
import DGamma.CP5L3R10OriginalBirthAccounting
import DGamma.CP5L3R10OriginalWithdrawnBirth
import DGamma.CP5L3R11UnsupportedParentBirthWithdrawn
import Data.List
import Data.List.Elem
import Data.Maybe
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| On each original, any accepted canonical schedule has this exact
||| withdrawn stamp roster. The forward direction uses the schedule's own
||| historical accounting; the converse uses original parent support, not
||| identification with the two-edge projection or the accepted scanner.
public export
0 l3r11CrossedCanonicalDiscardRoster : (side : Bool) ->
  (protocol : RegistrationProtocol Void (const Unit) Unit Void) ->
  (capital : IndependentCanonicalSchedule Nat Void Unit Void (const Unit) protocol
    (the (DecEq Nat) %search) (the (DecEq Void) %search) (DPair.fst (DPair.snd (l3r7FixtureReach side)))) ->
  (stamp : RegistrationGeneration Nat) ->
  ( Elem stamp (endpointWithdrawnGenerations (canonicalEndpoint (canonicalSchedule capital))) ->
      Elem stamp [MkRegistrationGeneration 3 8, MkRegistrationGeneration 1 2, MkRegistrationGeneration 2 4],
    Elem stamp [MkRegistrationGeneration 3 8, MkRegistrationGeneration 1 2, MkRegistrationGeneration 2 4] ->
      Elem stamp (endpointWithdrawnGenerations (canonicalEndpoint (canonicalSchedule capital))))
l3r11CrossedCanonicalDiscardRoster side protocol capital stamp =
  ( \withdrawn => case withdrawnRegistrationRemoved (canonicalRegistrationTree (canonicalSchedule capital)) stamp withdrawn of
      (_ ** (_ ** (birth ** (stamped, _)))) =>
        replace {p = \generation => Elem generation
          [MkRegistrationGeneration 3 8, MkRegistrationGeneration 1 2, MkRegistrationGeneration 2 4]}
          stamped (l3r10OriginalBirthAccounting side birth),
    \native => case l3r10OriginalWithdrawnBirth side stamp native of
      (parent ** (_ ** (birth ** stamped))) =>
        replace {p = \generation => Elem generation (endpointWithdrawnGenerations (canonicalEndpoint (canonicalSchedule capital)))}
          stamped (l3r11UnsupportedParentBirthWithdrawn (the (DecEq Nat) %search) (the (DecEq Void) %search)
            protocol capital birth (l3r9CrossedNoSupportedBirth side parent)))

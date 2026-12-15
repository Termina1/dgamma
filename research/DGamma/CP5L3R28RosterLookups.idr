module DGamma.CP5L3R28RosterLookups

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R7CheckedWord
import DGamma.CP5L3R7FixtureKey
import DGamma.CP5L3R7FixtureReach
import DGamma.CP5L3R7FixtureWord
import DGamma.CP5L3R7SiblingRenamings
import DGamma.CP5L3R28CrossedRegistration
import DGamma.CP5L3R28CrossedRosters
import DGamma.CP5L3R28RightReach
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| Lift the complete final environment reads to an arbitrary raw query.
public export
0 l3r28RosterLookups : (actor : Nat) ->
  ( lookupCurrentGeneration @{the (DecEq Nat) %search} actor (leftFinalGenerations l3r28CrossedRegistration) =
      lookupCurrentGeneration @{the (DecEq Nat) %search} actor
        [(0, MkRegistrationGeneration 0 0), (1, MkRegistrationGeneration 1 2),
         (2, MkRegistrationGeneration 2 4), (3, MkRegistrationGeneration 3 8)],
    lookupCurrentGeneration @{the (DecEq Nat) %search} actor (rightFinalGenerations l3r28CrossedRegistration) =
      lookupCurrentGeneration @{the (DecEq Nat) %search} actor
        [(0, MkRegistrationGeneration 0 0), (2, MkRegistrationGeneration 2 4)])
l3r28RosterLookups actor = case l3r28CrossedRosters of
  (liveLeft, liveRight, _, _) =>
    ( cong (lookupCurrentGeneration @{the (DecEq Nat) %search} actor) liveLeft,
      cong (lookupCurrentGeneration @{the (DecEq Nat) %search} actor) liveRight)

module DGamma.CP5L3R44ForkRetire

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5GeneratedOrchestrationMatched
import DGamma.CP5L3R7CheckedWord
import DGamma.CP5L3R7FixtureKey
import DGamma.CP5L3R21RetainedReach
import DGamma.CP5L3R21RetainedWord
import DGamma.CP5L3R33ActualFork
import DGamma.CP5L3R33RetiredFork
import DGamma.CP5L3R33RetirePacket
import DGamma.CP5L3R40RetireAtStamp
import DGamma.CP5L3R43FromLegacyRetire
import DGamma.CP5L3R43RetireAtStamp
import Data.List
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| The actual R33/R35 right Retire at edge 8, reified in the portable
||| predicate at current generation 2@5, not a retirement-bit comparison.
public export
0 l3r44ForkRetire : L3R43RetireAtStamp (the (DecEq Nat) %search)
  (rightTape l3r33ActualFork) (MkRegistrationGeneration 2 5)
l3r44ForkRetire = case l3r33RetirePacket of
  (packet ** (kind, _, _, stamp, _)) => l3r43FromLegacyRetire (packet ** (kind, stamp))

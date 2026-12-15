module DGamma.CP5L3R11CrossedOneNotVestigial

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R4ChildExcludesVestigial
import DGamma.CP5L3R7CheckedWord
import DGamma.CP5L3R7ExecuteWord
import DGamma.CP5L3R7FixtureComponents
import DGamma.CP5L3R7FixtureKey
import DGamma.CP5L3R7FixtureReach
import DGamma.CP5L3R7FixtureWord
import DGamma.CP5L3R11CrossedActualChild
import Data.List
import Data.Maybe
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| A discarded current generation need not be vestigial. The actual original
||| actor 1 is excluded from that branch on either tape, for any index.
public export
0 l3r11CrossedOneNotVestigial : (side : Bool) ->
  {current : GenerationEnvironment Nat} -> {discarded : List (RegistrationGeneration Nat)} ->
  VestigialEndpointGeneration Nat Void Unit Void (const Unit)
    (the (DecEq Nat) %search) (the (DecEq Void) %search) current discarded 1
    (DPair.fst (l3r7FixtureReach side)) -> Void
l3r11CrossedOneNotVestigial side packet = case l3r11CrossedActualChild side of
  (child ** (found, owned)) => l3r4ChildExcludesVestigial (the (DecEq Nat) %search)
    (the (DecEq Void) %search) 1 3 child found owned packet

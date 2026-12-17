module DGamma.CP5L3R4OneStepCanonical

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5ConfluenceCanonicalSortSpike
import DGamma.CP5ConfluenceDeletionChainSpike
import DGamma.CP5L3R1FirstDeletionChildless
import DGamma.CP5L3R4IndexedOneStepReduction
import DGamma.CP5L3R4OneStepCanonicalInputs
import DGamma.CP5L3R4SelectedHistory
import DGamma.Metatheory
import Data.List
import Decidable.Equality

%default total
%unbound_implicits off

||| Construct certified first-history canonical capital from the enrichment
||| and the actual survivor's sorting inputs. No equality is supplied by the
||| caller; the reduction and canonical producer compute both links.
public export
0 l3r4CanonicalFromOneStep :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  (protocol : RegistrationProtocol key value world error) ->
  {initial, finalState : SystemState name key value world error} ->
  (trace : Transitions initial finalState) ->
  OneStepCanonicalInputs name key world error value protocol nameEq keyEq trace ->
  (capital : IndependentCanonicalSchedule name key world error value protocol nameEq keyEq trace **
    endpointWithdrawnGenerations (canonicalEndpoint (canonicalSchedule capital)) =
      l3r1FirstDeletionGenerations (reductionDeletionDerivation (capitalReduction capital)))
l3r4CanonicalFromOneStep nameEq keyEq protocol trace
  (MkOneStepCanonicalInputs premises candidate step closed ordering sorted transport accounting) =
    (independentCanonicalScheduleSpike nameEq keyEq protocol trace premises
      (DPair.fst (l3r4IndexedOneStepReduction nameEq keyEq protocol trace premises candidate step closed))
      ordering sorted transport accounting
     ** trans (accountedWithdrawnExact accounting) (deletionWithdrawnGenerationsExact step))

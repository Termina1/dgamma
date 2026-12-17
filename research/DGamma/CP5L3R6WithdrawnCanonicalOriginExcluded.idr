module DGamma.CP5L3R6WithdrawnCanonicalOriginExcluded

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5ConfluenceCanonicalSortSpike
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.Metatheory
import Data.List.Elem
import Decidable.Equality

%default total
%unbound_implicits off

||| The canonical bridge's actual deletion/sorting replay origin cannot be
||| a withdrawn stamp. Use the checked identity of occurrence and tree maps,
||| not endpoint absence as a substitute for occurrence absence.
export
0 l3r6WithdrawnCanonicalOriginExcluded :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {protocol : RegistrationProtocol key value world error} ->
  {initial, finalState : SystemState name key value world error} ->
  {trace : Transitions initial finalState} ->
  (capital : IndependentCanonicalSchedule name key world error value protocol nameEq keyEq trace) ->
  (stamp : RegistrationGeneration name) ->
  (0 member : Elem stamp (endpointWithdrawnGenerations (canonicalEndpoint (canonicalSchedule capital)))) ->
  (parent : name) -> (component : Component key value world error) ->
  (birth : LocatedGeneratedRegistration (generationName stamp) parent component (canonicalTrace (canonicalSchedule capital))) ->
  (0 same : registrationGeneration (replayGeneratedRegistrationOrigin (canonicalOccurrenceCorrespondence capital) birth) = stamp) -> Void
l3r6WithdrawnCanonicalOriginExcluded capital stamp member parent component birth same =
  case withdrawnRegistrationRemoved (canonicalRegistrationTree (canonicalSchedule capital)) stamp member of
    (_ ** _ ** _ ** (_, noOrigin)) =>
      noOrigin parent component birth (trans
        (cong registrationGeneration (canonicalOriginIsReplayOrigin (canonicalRegistrationAuthentication capital) birth)) same)

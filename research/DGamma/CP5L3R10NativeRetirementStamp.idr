module DGamma.CP5L3R10NativeRetirementStamp

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5GeneratedOrchestrationMatched
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| Consume an observed stamp at a single site, reconstructing the exact
||| packet evidence from that same observation (not from a raw name).
public export
0 l3r10NativeRetirementStamp :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {site : Nat} ->
  {initial, finalState : SystemState name key value world error} ->
  {tape : Transitions initial finalState} ->
  (stamp : RegistrationGeneration name) ->
  (observed : Maybe (packet : LocatedGeneratedOrchestration name key world error value nameEq tape **
    (locatedActionOrdinal (generatedOccurrence packet) = site, generatedRemoval packet = False))) ->
  (0 exact : map (\view => generatedCurrent (DPair.fst view)) observed = Just stamp) ->
  (packet : LocatedGeneratedOrchestration name key world error value nameEq tape **
    (locatedActionOrdinal (generatedOccurrence packet) = site,
      generatedRemoval packet = False, generatedCurrent packet = stamp))
l3r10NativeRetirementStamp stamp Nothing Refl impossible
l3r10NativeRetirementStamp stamp (Just (packet ** (siteExact, kind))) exact =
  (packet ** (siteExact, kind, justInjective exact))

module DGamma.CP5L3R26ResolveClosingDemands

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R22PairedNativeScan
import DGamma.CP5L3R22ProjectPairedScan
import DGamma.CP5L3R22SurvivingMatch
import DGamma.CP5L3R23LiveResolution
import DGamma.CP5L3R23PairedLiveQueries
import DGamma.CP5L3R23PeerResidence
import DGamma.CP5L3R23ResolveAcceptedLiveQueries
import DGamma.CP5L3R26ClosingDemand
import DGamma.CP5L3R26DischargeClosingDemand
import DGamma.Metatheory
import Data.List.Elem
import Decidable.Equality

%default total
%unbound_implicits off

||| Discharge the closing-born demand in both original R23 queries on
||| the actual CP3 registration fold. No A9 is needed for this branch;
||| the retained peer residence/removal disjunction is unchanged.
public export
0 l3r26ResolveClosingDemands :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {mapping : RegistrationGenerationBijection name} ->
  {firstL, finalL, firstR, finalR : SystemState name key value world error} ->
  {left : Transitions firstL finalL} -> {right : Transitions firstR finalR} ->
  (registrations : RegistrationCorrespondenceByGeneration nameEq mapping left right) ->
  (alignedL : AlignedTransitions name key world error value nameEq keyEq left) ->
  (alignedR : AlignedTransitions name key world error value nameEq keyEq right) ->
  ( (actor : name) -> (stamp : RegistrationGeneration name) ->
      (found : lookupCurrentGeneration @{nameEq} actor (leftFinalGenerations registrations) = Just stamp) ->
      L3R26ClosingDemand (leftFinalIndex registrations)
        (fst (l3r23ResolveAcceptedLiveQueries registrations alignedL alignedR) actor stamp found),
    (actor : name) -> (stamp : RegistrationGeneration name) ->
      (found : lookupCurrentGeneration @{nameEq} actor (rightFinalGenerations registrations) = Just stamp) ->
      L3R26ClosingDemand (rightFinalIndex registrations)
        (snd (l3r23ResolveAcceptedLiveQueries registrations alignedL alignedR) actor stamp found) )
l3r26ResolveClosingDemands registrations alignedL alignedR =
  ( \actor, stamp, found => l3r26DischargeClosingDemand
      (nativeLeft (l3r22ProjectPairedScan (generationTraceCorrespondence registrations))) alignedL found
      (fst (l3r23ResolveAcceptedLiveQueries registrations alignedL alignedR) actor stamp found),
    \actor, stamp, found => l3r26DischargeClosingDemand
      (nativeRight (l3r22ProjectPairedScan (generationTraceCorrespondence registrations))) alignedR found
      (snd (l3r23ResolveAcceptedLiveQueries registrations alignedL alignedR) actor stamp found) )

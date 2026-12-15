module DGamma.CP5L3R26ConstrainO21ChosenQueries

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5GeneratedOrchestrationMatched
import DGamma.CP5L3R18ChosenEndpoint
import DGamma.CP5L3R22PairedNativeScan
import DGamma.CP5L3R22ProjectPairedScan
import DGamma.CP5L3R22SurvivingMatch
import DGamma.CP5L3R23LiveResolution
import DGamma.CP5L3R24ResidentPeer
import DGamma.CP5L3R25FinalRetainedPair
import DGamma.CP5L3R25ResolveO21StaticQueries
import DGamma.CP5L3R25StaticRetainedQueries
import DGamma.CP5L3R26ChosenRetainedParents
import DGamma.CP5L3R26ConstrainBackwardQuery
import DGamma.CP5L3R26ConstrainForwardQuery
import DGamma.CP5L3R26OnRetained
import DGamma.Metatheory
import Data.List.Elem
import Decidable.Equality

%default total
%unbound_implicits off

||| On both actual R25/O21 queries with A9, any supplied R18 result must
||| agree with the original map on the retained child's parent image.
||| This uses the chosen endpoint controls and does not choose a map.
public export
0 l3r26ConstrainO21ChosenQueries :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {initial, finalL, finalR : SystemState name key value world error} ->
  {left : Transitions initial finalL} -> {right : Transitions initial finalR} ->
  (inputs : SameOrchestrationModuloGenerated nameEq keyEq left right) ->
  (a9 : GeneratedOrchestrationMatched name key world error value nameEq left right (generatedGenerationBijection inputs)) ->
  (alignedL : AlignedTransitions name key world error value nameEq keyEq left) ->
  (alignedR : AlignedTransitions name key world error value nameEq keyEq right) ->
  (result : L3R18ChosenEndpoint nameEq keyEq inputs) ->
  ( (actor : name) -> (stamp : RegistrationGeneration name) ->
      (found : lookupCurrentGeneration @{nameEq} actor (leftFinalGenerations (generatedRegistrationTree inputs)) = Just stamp) ->
      L3R26OnRetained (\event, payload => L3R26ChosenRetainedParents (chosen result)
        (snd (snd (snd (snd (DPair.snd (DPair.snd payload)))))))
        (fst (l3r25ResolveO21StaticQueries inputs a9 alignedL alignedR) actor stamp found),
    (actor : name) -> (stamp : RegistrationGeneration name) ->
      (found : lookupCurrentGeneration @{nameEq} actor (rightFinalGenerations (generatedRegistrationTree inputs)) = Just stamp) ->
      L3R26OnRetained (\event, payload => L3R26ChosenRetainedParents (chosen result)
        (snd (snd (snd (snd (DPair.snd (DPair.snd payload)))))))
        (snd (l3r25ResolveO21StaticQueries inputs a9 alignedL alignedR) actor stamp found) )
l3r26ConstrainO21ChosenQueries inputs a9 alignedL alignedR result =
  ( l3r26ConstrainForwardQuery inputs result (l3r25ResolveO21StaticQueries inputs a9 alignedL alignedR),
    l3r26ConstrainBackwardQuery inputs result (l3r25ResolveO21StaticQueries inputs a9 alignedL alignedR) )

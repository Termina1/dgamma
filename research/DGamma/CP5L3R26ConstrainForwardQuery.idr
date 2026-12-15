module DGamma.CP5L3R26ConstrainForwardQuery

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R18ChosenEndpoint
import DGamma.CP5L3R22PairedNativeScan
import DGamma.CP5L3R22ProjectPairedScan
import DGamma.CP5L3R22SurvivingMatch
import DGamma.CP5L3R23LiveResolution
import DGamma.CP5L3R24ResidentPeer
import DGamma.CP5L3R25FinalRetainedPair
import DGamma.CP5L3R25StaticRetainedQueries
import DGamma.CP5L3R26ChosenRetainedParents
import DGamma.CP5L3R26ConstrainChosenParents
import DGamma.CP5L3R26OnRetained
import Data.List.Elem
import Decidable.Equality

%default total
%unbound_implicits off

||| Use the returned R25 forward child image, actual final cells, and
||| actual retained membership, on the same query's consumed match.
public export
0 l3r26ConstrainForwardQuery :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {initial, finalL, finalR : SystemState name key value world error} ->
  {left : Transitions initial finalL} -> {right : Transitions initial finalR} ->
  (inputs : SameOrchestrationModuloGenerated nameEq keyEq left right) ->
  (result : L3R18ChosenEndpoint nameEq keyEq inputs) ->
  (queries : L3R25StaticRetainedQueries (currentNameBijection (endpointRenaming inputs))
    (l3r22ProjectPairedScan (generationTraceCorrespondence (generatedRegistrationTree inputs)))) ->
  (actor : name) -> (stamp : RegistrationGeneration name) ->
  (found : lookupCurrentGeneration @{nameEq} actor (leftFinalGenerations (generatedRegistrationTree inputs)) = Just stamp) ->
  L3R26OnRetained (\event, payload => L3R26ChosenRetainedParents (chosen result)
        (snd (snd (snd (snd (DPair.snd (DPair.snd payload)))))))
    (fst queries actor stamp found)
l3r26ConstrainForwardQuery {name} {key} {world} {error} {value} {nameEq} {finalL} {finalR} {left} {right}
  inputs result queries actor stamp found = answer (fst queries actor stamp found)
  where
    0 answer : (reading : L3R23LiveResolution nameEq left
      (leftEvents (l3r22ProjectPairedScan (generationTraceCorrespondence (generatedRegistrationTree inputs))))
      (\event => (peer : RegistrationEvent name key world error value **
        match : L3R22SurvivingMatch nameEq (generatedGenerationBijection inputs) left right event peer **
        ( Elem peer (rightEvents (l3r22ProjectPairedScan (generationTraceCorrespondence (generatedRegistrationTree inputs)))),
          L3R24ResidentPeer nameEq finalR (rightFinalIndex (generatedRegistrationTree inputs)) peer,
          renameForward (currentNameBijection (endpointRenaming inputs)) actor = eventChild peer,
          renameBackward (currentNameBijection (endpointRenaming inputs)) (eventChild peer) = actor,
          L3R25FinalRetainedPair nameEq (currentNameBijection (endpointRenaming inputs)) finalL finalR
            (leftFinalIndex (generatedRegistrationTree inputs)) (rightFinalIndex (generatedRegistrationTree inputs))
            (retainedMatch match) ))) actor stamp) ->
      L3R26OnRetained (\event, payload => L3R26ChosenRetainedParents (chosen result)
        (snd (snd (snd (snd (DPair.snd (DPair.snd payload))))))) reading
    answer (L3R23LiveRoot _ _) = ()
    answer (L3R23LiveClosing _ _ _) = ()
    answer (L3R23LiveRetained _ event member _ sameChild _ _ exact (_ ** _ ** (_, _, forward, _, pair))) =
      l3r26ConstrainChosenParents inputs result member
        (trans (cong (\selected => lookupCurrentGeneration @{nameEq} selected (leftFinalGenerations (generatedRegistrationTree inputs)))
          sameChild) (trans found (cong Just (sym exact))))
        (trans (cong (renameForward (currentNameBijection (endpointRenaming inputs))) sameChild) forward) pair

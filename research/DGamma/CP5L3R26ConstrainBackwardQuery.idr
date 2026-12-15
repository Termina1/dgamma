module DGamma.CP5L3R26ConstrainBackwardQuery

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

||| Use the returned R25 left peer witness of a backward query. The
||| supplied endpoint is read at that exact left child, with the right
||| child and both parent coordinates identified by the same match.
public export
0 l3r26ConstrainBackwardQuery :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {initial, finalL, finalR : SystemState name key value world error} ->
  {left : Transitions initial finalL} -> {right : Transitions initial finalR} ->
  (inputs : SameOrchestrationModuloGenerated nameEq keyEq left right) ->
  (result : L3R18ChosenEndpoint nameEq keyEq inputs) ->
  (queries : L3R25StaticRetainedQueries (currentNameBijection (endpointRenaming inputs))
    (l3r22ProjectPairedScan (generationTraceCorrespondence (generatedRegistrationTree inputs)))) ->
  (actor : name) -> (stamp : RegistrationGeneration name) ->
  (found : lookupCurrentGeneration @{nameEq} actor (rightFinalGenerations (generatedRegistrationTree inputs)) = Just stamp) ->
  L3R26OnRetained (\event, payload => L3R26ChosenRetainedParents (chosen result)
        (snd (snd (snd (snd (DPair.snd (DPair.snd payload)))))))
    (snd queries actor stamp found)
l3r26ConstrainBackwardQuery {name} {key} {world} {error} {value} {nameEq} {finalL} {finalR} {left} {right}
  inputs result queries actor stamp found = answer (snd queries actor stamp found)
  where
    0 answer : (reading : L3R23LiveResolution nameEq right
      (rightEvents (l3r22ProjectPairedScan (generationTraceCorrespondence (generatedRegistrationTree inputs))))
      (\event => (peer : RegistrationEvent name key world error value **
        match : L3R22SurvivingMatch nameEq (generatedGenerationBijection inputs) left right peer event **
        ( Elem peer (leftEvents (l3r22ProjectPairedScan (generationTraceCorrespondence (generatedRegistrationTree inputs)))),
          L3R24ResidentPeer nameEq finalL (leftFinalIndex (generatedRegistrationTree inputs)) peer,
          renameBackward (currentNameBijection (endpointRenaming inputs)) actor = eventChild peer,
          renameForward (currentNameBijection (endpointRenaming inputs)) (eventChild peer) = actor,
          L3R25FinalRetainedPair nameEq (currentNameBijection (endpointRenaming inputs)) finalL finalR
            (leftFinalIndex (generatedRegistrationTree inputs)) (rightFinalIndex (generatedRegistrationTree inputs))
            (retainedMatch match) ))) actor stamp) ->
      L3R26OnRetained (\event, payload => L3R26ChosenRetainedParents (chosen result)
        (snd (snd (snd (snd (DPair.snd (DPair.snd payload))))))) reading
    answer (L3R23LiveRoot _ _) = ()
    answer (L3R23LiveClosing _ _ _) = ()
    answer (L3R23LiveRetained _ _ _ _ sameChild _ _ _ (_ ** _ ** (peerMember, living, _, forward, pair))) =
      l3r26ConstrainChosenParents inputs result peerMember (fst living) (trans forward (sym sameChild)) pair

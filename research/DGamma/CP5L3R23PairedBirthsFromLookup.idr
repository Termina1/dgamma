module DGamma.CP5L3R23PairedBirthsFromLookup

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5CurrentGenerationBirthSpike
import DGamma.CP5L3R22PairedNativeScan
import DGamma.CP5L3R22ProjectPairedScan
import DGamma.CP5L3R23CurrentNativeBirth
import Decidable.Equality

%default total
%unbound_implicits off

||| Recover births from either final index of the actual CP3 correspondence.
||| Both unilateral scans come from R22's fold of that same correspondence.
public export
0 l3r23PairedBirthsFromLookup :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {mapping : RegistrationGenerationBijection name} ->
  {firstL, finalL, firstR, finalR : SystemState name key value world error} ->
  {left : Transitions firstL finalL} -> {right : Transitions firstR finalR} ->
  (registrations : RegistrationCorrespondenceByGeneration nameEq mapping left right) ->
  ( (child : name) -> (stamp : RegistrationGeneration name) ->
      lookupCurrentGeneration @{nameEq} child (leftFinalGenerations registrations) = Just stamp ->
      CurrentGenerationBirth name key world error value left child stamp,
    (child : name) -> (stamp : RegistrationGeneration name) ->
      lookupCurrentGeneration @{nameEq} child (rightFinalGenerations registrations) = Just stamp ->
      CurrentGenerationBirth name key world error value right child stamp )
l3r23PairedBirthsFromLookup registrations =
  recover (l3r22ProjectPairedScan (generationTraceCorrespondence registrations))
  where
    0 recover :
      L3R22PairedNativeScan nameEq mapping Z emptyRegistrationIndex left (leftFinalIndex registrations)
        Z emptyRegistrationIndex right (rightFinalIndex registrations) [] [] ->
      ( (child : name) -> (stamp : RegistrationGeneration name) ->
          lookupCurrentGeneration @{nameEq} child (leftFinalGenerations registrations) = Just stamp ->
          CurrentGenerationBirth name key world error value left child stamp,
        (child : name) -> (stamp : RegistrationGeneration name) ->
          lookupCurrentGeneration @{nameEq} child (rightFinalGenerations registrations) = Just stamp ->
          CurrentGenerationBirth name key world error value right child stamp )
    recover paired = (l3r23CurrentNativeBirth (nativeLeft paired), l3r23CurrentNativeBirth (nativeRight paired))

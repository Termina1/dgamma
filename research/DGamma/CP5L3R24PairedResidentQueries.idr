module DGamma.CP5L3R24PairedResidentQueries

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R22PairedNativeScan
import DGamma.CP5L3R22SurvivingMatch
import DGamma.CP5L3R23LiveResolution
import DGamma.CP5L3R24ResidentPeer
import Data.List.Elem
import Decidable.Equality

%default total
%unbound_implicits off

||| Strengthen only the retained branch of the two R23 queries. Keep the
||| consumed event match, returning the opposite original cell instead of a
||| disjunction between its residence and removal.
public export
L3R24PairedResidentQueries :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {mapping : RegistrationGenerationBijection name} ->
  {firstL, finalL, firstR, finalR : SystemState name key value world error} ->
  {left : Transitions firstL finalL} -> {right : Transitions firstR finalR} ->
  {leftEnd, rightEnd : RegistrationIndexState name} ->
  L3R22PairedNativeScan nameEq mapping Z emptyRegistrationIndex left leftEnd Z emptyRegistrationIndex right rightEnd [] [] -> Type
L3R24PairedResidentQueries {name} {key} {world} {error} {value} {nameEq} {mapping}
  {finalL} {finalR} {left} {right} {leftEnd} {rightEnd} scans =
  ( (child : name) -> (stamp : RegistrationGeneration name) ->
      lookupCurrentGeneration @{nameEq} child (indexedLiveGenerations leftEnd) = Just stamp ->
      L3R23LiveResolution nameEq left (leftEvents scans)
        (\from => (to : RegistrationEvent name key world error value **
          (Elem to (rightEvents scans), L3R22SurvivingMatch nameEq mapping left right from to,
           L3R24ResidentPeer nameEq finalR rightEnd to))) child stamp,
    (child : name) -> (stamp : RegistrationGeneration name) ->
      lookupCurrentGeneration @{nameEq} child (indexedLiveGenerations rightEnd) = Just stamp ->
      L3R23LiveResolution nameEq right (rightEvents scans)
        (\from => (to : RegistrationEvent name key world error value **
          (Elem to (leftEvents scans), L3R22SurvivingMatch nameEq mapping left right to from,
           L3R24ResidentPeer nameEq finalL leftEnd to))) child stamp )

module DGamma.CP5L3R23PairedLiveQueries

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R22PairedNativeScan
import DGamma.CP5L3R22SurvivingMatch
import DGamma.CP5L3R23LiveResolution
import DGamma.CP5L3R23PeerResidence
import Data.List.Elem
import Decidable.Equality

%default total
%unbound_implicits off

||| Both final-index queries. The retained arm carries the shared native
||| match, so the opposite cell or first removal is about that exact cut.
public export
L3R23PairedLiveQueries :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {mapping : RegistrationGenerationBijection name} ->
  {firstL, finalL, firstR, finalR : SystemState name key value world error} ->
  {left : Transitions firstL finalL} -> {right : Transitions firstR finalR} ->
  {leftEnd, rightEnd : RegistrationIndexState name} ->
  L3R22PairedNativeScan nameEq mapping Z emptyRegistrationIndex left leftEnd Z emptyRegistrationIndex right rightEnd [] [] -> Type
L3R23PairedLiveQueries {name} {key} {world} {error} {value} {nameEq} {mapping} {left} {right} {leftEnd} {rightEnd} scans =
  ( (child : name) -> (stamp : RegistrationGeneration name) ->
      lookupCurrentGeneration @{nameEq} child (indexedLiveGenerations leftEnd) = Just stamp ->
      L3R23LiveResolution nameEq left (leftEvents scans)
        (\from => (to : RegistrationEvent name key world error value **
          (Elem to (rightEvents scans),
           (match : L3R22SurvivingMatch nameEq mapping left right from to **
            L3R23PeerResidence nameEq rightEnd (cutR match))))) child stamp,
    (child : name) -> (stamp : RegistrationGeneration name) ->
      lookupCurrentGeneration @{nameEq} child (indexedLiveGenerations rightEnd) = Just stamp ->
      L3R23LiveResolution nameEq right (rightEvents scans)
        (\from => (to : RegistrationEvent name key world error value **
          (Elem to (leftEvents scans),
           (match : L3R22SurvivingMatch nameEq mapping left right to from **
            L3R23PeerResidence nameEq leftEnd (cutL match))))) child stamp )

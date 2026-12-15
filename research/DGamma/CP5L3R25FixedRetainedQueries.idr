module DGamma.CP5L3R25FixedRetainedQueries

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

||| On a retained hit the query gives the consumed match, the peer's
||| literal final cell, and its coordinate in the original current map.
||| Root and closing-born hits retain their independent local provenance.
public export
L3R25FixedRetainedQueries :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {mapping : RegistrationGenerationBijection name} ->
  {firstL, finalL, firstR, finalR : SystemState name key value world error} ->
  {left : Transitions firstL finalL} -> {right : Transitions firstR finalR} ->
  {leftEnd, rightEnd : RegistrationIndexState name} ->
  NameBijection name ->
  L3R22PairedNativeScan nameEq mapping Z emptyRegistrationIndex left leftEnd Z emptyRegistrationIndex right rightEnd [] [] -> Type
L3R25FixedRetainedQueries {name} {key} {world} {error} {value} {nameEq} {mapping}
  {finalL} {finalR} {left} {right} {leftEnd} {rightEnd} raw scans =
  ( (actor : name) -> (stamp : RegistrationGeneration name) ->
      lookupCurrentGeneration @{nameEq} actor (indexedLiveGenerations leftEnd) = Just stamp ->
      L3R23LiveResolution nameEq left (leftEvents scans)
        (\from => (to : RegistrationEvent name key world error value **
          (Elem to (rightEvents scans), L3R22SurvivingMatch nameEq mapping left right from to,
           L3R24ResidentPeer nameEq finalR rightEnd to, renameForward raw actor = eventChild to))) actor stamp,
    (actor : name) -> (stamp : RegistrationGeneration name) ->
      lookupCurrentGeneration @{nameEq} actor (indexedLiveGenerations rightEnd) = Just stamp ->
      L3R23LiveResolution nameEq right (rightEvents scans)
        (\from => (to : RegistrationEvent name key world error value **
          (Elem to (leftEvents scans), L3R22SurvivingMatch nameEq mapping left right to from,
           L3R24ResidentPeer nameEq finalL leftEnd to, renameBackward raw actor = eventChild to))) actor stamp )

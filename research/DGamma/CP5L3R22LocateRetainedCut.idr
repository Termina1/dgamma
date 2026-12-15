module DGamma.CP5L3R22LocateRetainedCut

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R22IndexPrefix
import DGamma.CP5L3R22RetainedCut
import DGamma.CP5O20GlobalActivationHistorySpike
import Data.List.Elem
import Decidable.Equality

%default total
%unbound_implicits off

||| Follow membership through the actual accepted scanner. Only its retained
||| constructor can stop the traversal; edges and index updates are reused.
public export
0 l3r22LocateRetainedCut :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} ->
  {initial, finalState : SystemState name key value world error} ->
  {whole : Transitions initial finalState} ->
  {finalIndex : RegistrationIndexState name} ->
  {events : List (RegistrationEvent name key world error value)} ->
  (0 scan : O20NativeActivationScan nameEq Z emptyRegistrationIndex whole finalIndex events) ->
  (event : RegistrationEvent name key world error value) -> Elem event events ->
  L3R22RetainedCut nameEq whole event
l3r22LocateRetainedCut {name} {key} {world} {error} {value} {nameEq} {finalState} {whole} {finalIndex} scan event member =
  seek (L3R22AtOrigin whole) scan event member
  where
    0 seek : {hereState : SystemState name key value world error} ->
      {tape : Transitions hereState finalState} -> {site : Nat} -> {index : RegistrationIndexState name} ->
      {events : List (RegistrationEvent name key world error value)} ->
      L3R22IndexPrefix nameEq whole tape site index ->
      O20NativeActivationScan nameEq site index tape finalIndex events ->
      (wanted : RegistrationEvent name key world error value) -> Elem wanted events ->
      L3R22RetainedCut nameEq whole wanted
    seek prior O20ActivationScanEnd wanted member = absurd member
    seek prior (O20ActivationScanOrdinary action edge rest shape ordinary later) wanted member =
      seek (L3R22PastOrdinary action edge rest shape ordinary prior) later wanted member
    seek prior (O20ActivationScanDeleted edge rest shape deleted later) wanted member =
      seek (L3R22PastDeleted edge rest shape deleted prior) later wanted member
    seek {site} {index = index@(MkRegistrationIndexState _ _ _ _)} prior (O20ActivationScanRetained edge rest shape retained later) _ Here =
      MkL3R22RetainedCut site index _ _ edge rest prior shape Refl retained
    seek prior (O20ActivationScanRetained edge rest shape retained later) wanted (There member) =
      seek (L3R22PastRetained edge rest shape retained prior) later wanted member

module DGamma.CP5L3R25RetainedNotDiscarded

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R25RetainedDiscardIncoming
import DGamma.CP5O20GlobalActivationHistorySpike
import Data.List.Elem
import Decidable.Equality

%default total
%unbound_implicits off

||| On the original empty-origin scan, every retained stamp is excluded
||| from the final discarded list. This does not require final residence.
public export
0 l3r25RetainedNotDiscarded :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {first, finalState : SystemState name key value world error} ->
  {tape : Transitions first finalState} -> {finalIndex : RegistrationIndexState name} ->
  {events : List (RegistrationEvent name key world error value)} ->
  O20NativeActivationScan nameEq Z emptyRegistrationIndex tape finalIndex events ->
  (event : RegistrationEvent name key world error value) -> Elem event events ->
  Not (Elem (eventChildGeneration event) (indexedDeletedGenerations finalIndex))
l3r25RetainedNotDiscarded scan event retained discarded =
  absurd (l3r25RetainedDiscardIncoming scan event retained discarded)

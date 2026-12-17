module DGamma.CP5L3R13LiftScannedControl

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R13ScannedControl
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

public export
0 l3r13LiftScannedControl :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {site : Nat} -> {live : GenerationEnvironment name} ->
  {first, middle, end : SystemState name key value world error} ->
  {row : (Nat, Bool, RegistrationGeneration name)} ->
  (step : Transition first middle) -> (rest : Transitions middle end) ->
  L3R13ScannedControl name key world error value nameEq (S site)
    (advanceGenerationEnvironment @{nameEq} site (transitionAction step) live) rest row ->
  L3R13ScannedControl name key world error value nameEq site live (MoreTransitions step rest) row
l3r13LiftScannedControl {site} step rest
  (L3R13ScannedAt action (MkLocatedActionOccurrence before afterState earlier event suffix exact split)
    last lastLive scanned atSite observed) =
  L3R13ScannedAt action
    (MkLocatedActionOccurrence before afterState (MoreTransitions step earlier) event suffix exact
      (cong (MoreTransitions step) split)) last lastLive
    (GenerationTraceScanStep step earlier scanned)
    (trans atSite (plusSuccRightSucc site (transitionCount earlier))) observed

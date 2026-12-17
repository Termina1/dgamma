module DGamma.CP5L3R22SurvivingBegin

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R22CutActivationLookup
import DGamma.CP5L3R22LocateRetainedCut
import DGamma.CP5L3R22OpeningRows
import DGamma.CP5L3R22ParentOpening
import DGamma.CP5L3R22RetainedCut
import DGamma.CP5L3R22ScanOpeningRows
import DGamma.CP5O20GlobalActivationHistorySpike
import DGamma.CP5RegistrationParentBirthSpike
import DGamma.Metatheory
import Data.List.Elem
import Decidable.Equality

%default total
%unbound_implicits off

||| Produce the native opening for an arbitrary accepted retained scanner
||| member. The exact source and no-Unload post-birth proof stay in the cut;
||| the marker has an actual boundary-free gap and one stamp at both ends.
public export
0 l3r22SurvivingBegin :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {initial, finalState : SystemState name key value world error} ->
  {whole : Transitions initial finalState} -> {finalIndex : RegistrationIndexState name} ->
  {events : List (RegistrationEvent name key world error value)} ->
  AlignedTransitions name key world error value nameEq keyEq whole ->
  O20NativeActivationScan nameEq Z emptyRegistrationIndex whole finalIndex events ->
  (event : RegistrationEvent name key world error value) -> Elem event events ->
  (cut : L3R22RetainedCut nameEq whole event **
    L3R22ParentOpening nameEq (eventParent event) (survivingActivation (retainedAtCut cut))
      whole (MoreTransitions (birthEdge cut) (postBirthTape cut)) (birthIndex cut))
l3r22SurvivingBegin {name} {nameEq} aligned scan event member =
  authenticate (l3r22LocateRetainedCut scan event member)
  where
    0 authenticate : (cut : L3R22RetainedCut nameEq whole event) ->
      (located : L3R22RetainedCut nameEq whole event **
        L3R22ParentOpening nameEq (eventParent event) (survivingActivation (retainedAtCut located))
          whole (MoreTransitions (birthEdge located) (postBirthTape located)) (birthIndex located))
    authenticate cut =
      (cut ** authenticateOpeningRow (l3r22ScanOpeningRows aligned (retainedPrefix cut)) (eventParent event)
        (survivingActivation (retainedAtCut cut))
        (parentActivationEntryFromLookup name nameEq (eventParent event) (indexedParentActivations (birthIndex cut))
          (survivingActivation (retainedAtCut cut)) (l3r22CutActivationLookup cut)))

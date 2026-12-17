module DGamma.CP5L3R39RetainedStampUnique

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R25RetainedSiteFloor
import DGamma.CP5O20GlobalActivationHistorySpike
import Data.List.Elem
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

||| On one native scan, no two different retained descriptors have the
||| same stamp: a tail event is strictly later than this retained head.
public export
0 l3r39RetainedStampUnique :
  {name, key, world, error : Type} -> {value : key -> Type} -> {nameEq : DecEq name} ->
  {initial, end : SystemState name key value world error} -> {tape : Transitions initial end} ->
  {site : Nat} -> {index, finalIndex : RegistrationIndexState name} ->
  {events : List (RegistrationEvent name key world error value)} ->
  O20NativeActivationScan nameEq site index tape finalIndex events ->
  (eventA, eventB : RegistrationEvent name key world error value) ->
  Elem eventA events -> Elem eventB events -> eventChildGeneration eventA = eventChildGeneration eventB -> eventA = eventB
l3r39RetainedStampUnique O20ActivationScanEnd _ _ member _ _ = absurd member
l3r39RetainedStampUnique (O20ActivationScanOrdinary _ _ _ _ _ later) a b inA inB same =
  l3r39RetainedStampUnique later a b inA inB same
l3r39RetainedStampUnique (O20ActivationScanDeleted _ _ _ _ later) a b inA inB same =
  l3r39RetainedStampUnique later a b inA inB same
l3r39RetainedStampUnique (O20ActivationScanRetained _ _ _ _ later) _ _ Here Here _ = Refl
l3r39RetainedStampUnique {site} {index = MkRegistrationIndexState _ _ _ _}
    (O20ActivationScanRetained _ _ _ _ later) _ b Here (There inB) same =
  void (succNotLTEpred (replace {p = LTE (S site)} (sym (cong generationBirthOrdinal same))
    (l3r25RetainedSiteFloor later b inB)))
l3r39RetainedStampUnique {site} {index = MkRegistrationIndexState _ _ _ _}
    (O20ActivationScanRetained _ _ _ _ later) a _ (There inA) Here same =
  void (succNotLTEpred (replace {p = LTE (S site)} (cong generationBirthOrdinal same)
    (l3r25RetainedSiteFloor later a inA)))
l3r39RetainedStampUnique (O20ActivationScanRetained _ _ _ _ later) a b (There inA) (There inB) same =
  l3r39RetainedStampUnique later a b inA inB same

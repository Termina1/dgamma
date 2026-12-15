module DGamma.CP5L3R25RetainedSiteFloor

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5O20GlobalActivationHistorySpike
import Data.List.Elem
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

||| Membership in the retained word identifies a physical birth at or
||| after the start of this exact unilateral scanner segment.
public export
0 l3r25RetainedSiteFloor :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {first, finalState : SystemState name key value world error} ->
  {tape : Transitions first finalState} ->
  {site : Nat} -> {index, finalIndex : RegistrationIndexState name} ->
  {events : List (RegistrationEvent name key world error value)} ->
  O20NativeActivationScan nameEq site index tape finalIndex events ->
  (event : RegistrationEvent name key world error value) -> Elem event events ->
  LTE site (generationBirthOrdinal (eventChildGeneration event))
l3r25RetainedSiteFloor O20ActivationScanEnd event member = absurd member
l3r25RetainedSiteFloor (O20ActivationScanOrdinary _ _ _ _ _ later) event member =
  lteSuccLeft (l3r25RetainedSiteFloor later event member)
l3r25RetainedSiteFloor (O20ActivationScanDeleted _ _ _ _ later) event member =
  lteSuccLeft (l3r25RetainedSiteFloor later event member)
l3r25RetainedSiteFloor {index = MkRegistrationIndexState _ _ _ _}
  (O20ActivationScanRetained _ _ _ _ later) _ Here = reflexive
l3r25RetainedSiteFloor (O20ActivationScanRetained _ _ _ _ later) event (There member) =
  lteSuccLeft (l3r25RetainedSiteFloor later event member)

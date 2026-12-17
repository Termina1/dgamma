module DGamma.CP5L3R67PortableReadAtClosing

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R23ClosingCut
import DGamma.CP5L3R39FrameClosingBirthParent
import DGamma.CP5L3R43EqualScanCut
import DGamma.CP5L3R43ParentAtBirth
import DGamma.CP5L3R43ParentFrameAtNativeBirth
import DGamma.CP5O20GlobalActivationHistorySpike
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| A portable witness may choose its own proof objects. Its exact prefix
||| read agrees with the framed read, and the same current child lookup
||| identifies the parent of the closing cut without equating witnesses.
public export
0 l3r67PortableReadAtClosing :
  {name, key, world, error : Type} -> {value : key -> Type} -> {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {initial, end : SystemState name key value world error} -> {tape : Transitions initial end} ->
  {finalIndex : RegistrationIndexState name} -> {events : List (RegistrationEvent name key world error value)} ->
  {child, observedParent, closingParent : name} -> {observedComponent, closingComponent : Component key value world error} ->
  {site : Nat} ->
  O20NativeActivationScan nameEq Z emptyRegistrationIndex tape finalIndex events ->
  AlignedTransitions name key world error value nameEq keyEq tape ->
  (observed : LocatedGeneratedRegistration child observedParent observedComponent tape) ->
  (readback : L3R43ParentAtBirth nameEq observed) ->
  lookupCurrentGeneration @{nameEq} child (indexedLiveGenerations finalIndex) = Just (registrationGeneration observed) ->
  (cut : L3R23ClosingCut nameEq tape child closingParent closingComponent site) ->
  lookupCurrentGeneration @{nameEq} child (indexedLiveGenerations finalIndex) = Just (MkRegistrationGeneration child site) ->
  parentBirthStamp readback = activationParentGeneration (deletedActivation (closureAtBirth cut))
l3r67PortableReadAtClosing {nameEq} {finalIndex} {observedParent} scanned aligned observed readback observedCurrent cut cutCurrent =
  case l3r43ParentFrameAtNativeBirth scanned aligned observed observedCurrent of
    (framed ** _ ** (observedFound, observedOwned, observedAtParent)) =>
      case l3r39FrameClosingBirthParent scanned aligned cut cutCurrent of
        (_ ** (closedFound, _, closedOwned, closedAtParent)) => trans (exactRead framed)
          (justInjective (trans (sym observedAtParent)
            (trans (cong (\owner => lookupCurrentGeneration @{nameEq} owner (indexedLiveGenerations finalIndex))
              (sameParent (trans (sym observedOwned)
                (trans (cong fiberParent (justInjective (trans (sym observedFound) closedFound))) closedOwned))))
              closedAtParent)))
  where
    0 sameParent : {a, b : name} -> ChildOf a = ChildOf b -> a = b
    sameParent Refl = Refl

    0 exactRead : (framed : L3R43ParentAtBirth nameEq observed) -> parentBirthStamp readback = parentBirthStamp framed
    exactRead framed = justInjective (trans (sym (parentStampRead readback))
      (trans (cong (lookupCurrentGeneration @{nameEq} observedParent)
        (l3r43EqualScanCut (MoreTransitions (registrationTransition observed) (afterRegistration observed))
          (MoreTransitions (registrationTransition observed) (afterRegistration observed)) Refl Refl
          (parentPrefixScan readback) (parentPrefixScan framed))) (parentStampRead framed)))

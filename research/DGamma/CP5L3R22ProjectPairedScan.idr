module DGamma.CP5L3R22ProjectPairedScan

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R22ConsumeLeftMatch
import DGamma.CP5L3R22ConsumeRightMatch
import DGamma.CP5L3R22MatchDomains
import DGamma.CP5L3R22PairedNativeScan
import DGamma.CP5L3R22QueueMembership
import DGamma.CP5O20GlobalActivationHistorySpike
import Data.List
import Data.List.Elem
import Decidable.Equality

%default total
%unbound_implicits off

||| Project both actual sides and their shared finite match in ONE traversal
||| of accepted CP3 correspondence. There is no new event matching heuristic.
public export
0 l3r22ProjectPairedScan :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {mapping : RegistrationGenerationBijection name} ->
  {firstL, finalL, firstR, finalR : SystemState name key value world error} ->
  {left : Transitions firstL finalL} -> {right : Transitions firstR finalR} ->
  {leftSite, rightSite : Nat} -> {leftStart, leftEnd, rightStart, rightEnd : RegistrationIndexState name} ->
  {pendingL, pendingR : List (RegistrationEvent name key world error value)} ->
  RegistrationTraceCorrespondence nameEq mapping leftSite leftStart left leftEnd rightSite rightStart right rightEnd pendingL pendingR ->
  L3R22PairedNativeScan nameEq mapping leftSite leftStart left leftEnd rightSite rightStart right rightEnd pendingL pendingR
l3r22ProjectPairedScan RegistrationCorrespondenceEnd =
  MkL3R22PairedNativeScan [] [] O20ActivationScanEnd O20ActivationScanEnd
    (MkL3R22MatchDomains (\_, member => case member of Left empty => absurd empty; Right empty => absurd empty)
      (\_, member => case member of Left empty => absurd empty; Right empty => absurd empty))
l3r22ProjectPairedScan (SkipLeftNonRegistration action edge rest shape ordinary later) =
  case l3r22ProjectPairedScan later of
    MkL3R22PairedNativeScan ls rs lsScan rsScan matches =>
      MkL3R22PairedNativeScan ls rs (O20ActivationScanOrdinary action edge rest shape ordinary lsScan) rsScan matches
l3r22ProjectPairedScan (SkipRightNonRegistration action edge rest shape ordinary later) =
  case l3r22ProjectPairedScan later of
    MkL3R22PairedNativeScan ls rs lsScan rsScan matches =>
      MkL3R22PairedNativeScan ls rs lsScan (O20ActivationScanOrdinary action edge rest shape ordinary rsScan) matches
l3r22ProjectPairedScan (DiscardLeftDeletedRegistration edge rest shape discarded later) =
  case l3r22ProjectPairedScan later of
    MkL3R22PairedNativeScan ls rs lsScan rsScan matches =>
      MkL3R22PairedNativeScan ls rs (O20ActivationScanDeleted edge rest shape discarded lsScan) rsScan matches
l3r22ProjectPairedScan (DiscardRightDeletedRegistration edge rest shape discarded later) =
  case l3r22ProjectPairedScan later of
    MkL3R22PairedNativeScan ls rs lsScan rsScan matches =>
      MkL3R22PairedNativeScan ls rs lsScan (O20ActivationScanDeleted edge rest shape discarded rsScan) matches
l3r22ProjectPairedScan {nameEq} {leftSite} {leftStart}
  (QueueLeftGeneratedRegistration {child} {parent} {component} edge rest shape retained later) =
  case l3r22ProjectPairedScan later of
    MkL3R22PairedNativeScan ls rs lsScan rsScan matches =>
      MkL3R22PairedNativeScan (registrationEventAt @{nameEq} leftSite leftStart child parent component :: ls) rs
        (O20ActivationScanRetained edge rest shape retained lsScan) rsScan
        (MkL3R22MatchDomains
          (\event, member => matchForward matches event (fst l3r22QueueMembership member))
          (\event, member => case matchBackward matches event member of
            (peer ** (found, exact)) => (peer ** (snd l3r22QueueMembership found, exact))))
l3r22ProjectPairedScan {nameEq} {rightSite} {rightStart}
  (QueueRightGeneratedRegistration {child} {parent} {component} edge rest shape retained later) =
  case l3r22ProjectPairedScan later of
    MkL3R22PairedNativeScan ls rs lsScan rsScan matches =>
      MkL3R22PairedNativeScan ls (registrationEventAt @{nameEq} rightSite rightStart child parent component :: rs)
        lsScan (O20ActivationScanRetained edge rest shape retained rsScan)
        (MkL3R22MatchDomains
          (\event, member => case matchForward matches event member of
            (peer ** (found, exact)) => (peer ** (snd l3r22QueueMembership found, exact)))
          (\event, member => matchBackward matches event (fst l3r22QueueMembership member)))
l3r22ProjectPairedScan {nameEq} {leftSite} {leftStart}
  (MatchLeftWithPendingRight {child} {parent} {component} edge rest shape retained prior rightEvent further matched later) =
  case l3r22ProjectPairedScan later of
    MkL3R22PairedNativeScan ls rs lsScan rsScan matches =>
      MkL3R22PairedNativeScan (registrationEventAt @{nameEq} leftSite leftStart child parent component :: ls) rs
        (O20ActivationScanRetained edge rest shape retained lsScan) rsScan
        (l3r22ConsumeLeftMatch prior rightEvent further matched matches)
l3r22ProjectPairedScan {nameEq} {rightSite} {rightStart}
  (MatchRightWithPendingLeft {child} {parent} {component} edge rest shape retained prior leftEvent further matched later) =
  case l3r22ProjectPairedScan later of
    MkL3R22PairedNativeScan ls rs lsScan rsScan matches =>
      MkL3R22PairedNativeScan ls (registrationEventAt @{nameEq} rightSite rightStart child parent component :: rs)
        lsScan (O20ActivationScanRetained edge rest shape retained rsScan)
        (l3r22ConsumeRightMatch prior leftEvent further matched matches)

module DGamma.CP5L3R23TraceRetainedResidence

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R22ExtendLiveScan
import DGamma.CP5L3R22ReadLivePrefix
import DGamma.CP5L3R22RetainedCut
import DGamma.CP5L3R23CurrentNativeFiber
import DGamma.CP5L3R23DropGenerationPrefix
import DGamma.CP5L3R23FollowStamp
import DGamma.CP5L3R23NativeGenerationProjection
import DGamma.CP5L3R23PeerResidence
import DGamma.CP5L3R23RetainedStampAfterBirth
import DGamma.CP5O20GlobalActivationHistorySpike
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| Inspect the actual suffix after the retained birth in the native scan.
||| No endpoint correspondence or foreign final-stamp law is needed.
public export
0 l3r23TraceRetainedResidence :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {initial, finalState : SystemState name key value world error} ->
  {whole : Transitions initial finalState} -> {finalIndex : RegistrationIndexState name} ->
  {event : RegistrationEvent name key world error value} ->
  {events : List (RegistrationEvent name key world error value)} ->
  O20NativeActivationScan nameEq Z emptyRegistrationIndex whole finalIndex events ->
  AlignedTransitions name key world error value nameEq keyEq whole ->
  (cut : L3R22RetainedCut nameEq whole event) -> L3R23PeerResidence nameEq finalIndex cut
l3r23TraceRetainedResidence {nameEq} {finalIndex} {event} scan aligned cut =
  case l3r22ReadLivePrefix (retainedPrefix cut) of
    (prior ** (decomposed, _, beforeScan)) =>
      case l3r22ExtendLiveScan prior beforeScan (birthEdge cut) (postBirthTape cut) of
        (extended ** (appended, _, afterScan)) => case l3r23NativeGenerationProjection scan of
          (last ** fullScan) =>
            case l3r23FollowStamp (eventChild event) (eventChildGeneration event) aligned extended
              (trans appended decomposed) afterScan
              (l3r23DropGenerationPrefix afterScan (replace {p = \tape => GenerationTraceScan nameEq Z [] tape last
                (indexedLiveGenerations finalIndex)} (sym (trans appended decomposed)) fullScan))
              (l3r23RetainedStampAfterBirth cut) of
                Left current => Left (current, l3r23CurrentNativeFiber scan aligned (eventChild event) (eventChildGeneration event) current)
                Right removed => Right removed

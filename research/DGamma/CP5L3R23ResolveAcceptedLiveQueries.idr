module DGamma.CP5L3R23ResolveAcceptedLiveQueries

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R22PairedNativeScan
import DGamma.CP5L3R22ProjectPairedScan
import DGamma.CP5L3R22ResolveSurvivingMatch
import DGamma.CP5L3R22RetainedCut
import DGamma.CP5L3R22SurvivingMatch
import DGamma.CP5L3R23ConsumeLiveOrigin
import DGamma.CP5L3R23FirstStampedRemove
import DGamma.CP5L3R23LiveResolution
import DGamma.CP5L3R23PairedLiveQueries
import DGamma.CP5L3R23PeerResidence
import DGamma.CP5L3R23TraceRetainedResidence
import DGamma.Metatheory
import Data.List.Elem
import Decidable.Equality

%default total
%unbound_implicits off

||| From a final lookup in either original of the accepted correspondence,
||| recover the origin and use the consumed match only for a retained birth.
||| The other original then gives same-stamp residence or its first removal.
public export
0 l3r23ResolveAcceptedLiveQueries :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {mapping : RegistrationGenerationBijection name} ->
  {firstL, finalL, firstR, finalR : SystemState name key value world error} ->
  {left : Transitions firstL finalL} -> {right : Transitions firstR finalR} ->
  (registrations : RegistrationCorrespondenceByGeneration nameEq mapping left right) ->
  AlignedTransitions name key world error value nameEq keyEq left ->
  AlignedTransitions name key world error value nameEq keyEq right ->
  L3R23PairedLiveQueries (l3r22ProjectPairedScan (generationTraceCorrespondence registrations))
l3r23ResolveAcceptedLiveQueries {name} {key} {world} {error} {value} {nameEq} {mapping} {left} {right}
  registrations alignedL alignedR = resolve (l3r22ProjectPairedScan (generationTraceCorrespondence registrations))
  where
    0 resolve : (scans : L3R22PairedNativeScan nameEq mapping Z emptyRegistrationIndex left (leftFinalIndex registrations)
        Z emptyRegistrationIndex right (rightFinalIndex registrations) [] []) -> L3R23PairedLiveQueries scans
    resolve scans = case l3r22ResolveSurvivingMatch scans alignedL alignedR of
      (queryL, queryR) =>
        ( l3r23ConsumeLiveOrigin (nativeLeft scans)
            (\event, member => case queryL event member of
              (peer ** (found, matched)) => (peer ** (found,
                (matched ** l3r23TraceRetainedResidence (nativeRight scans) alignedR (cutR matched))))),
          l3r23ConsumeLiveOrigin (nativeRight scans)
            (\event, member => case queryR event member of
              (peer ** (found, matched)) => (peer ** (found,
                (matched ** l3r23TraceRetainedResidence (nativeLeft scans) alignedL (cutL matched))))) )

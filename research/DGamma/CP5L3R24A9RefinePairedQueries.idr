module DGamma.CP5L3R24A9RefinePairedQueries

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5GeneratedOrchestrationMatched
import DGamma.CP5L3R22PairedNativeScan
import DGamma.CP5L3R22SurvivingMatch
import DGamma.CP5L3R23LiveResolution
import DGamma.CP5L3R23NativeGenerationProjection
import DGamma.CP5L3R23PairedLiveQueries
import DGamma.CP5L3R23PeerResidence
import DGamma.CP5L3R24A9EnsureLeftPeer
import DGamma.CP5L3R24A9EnsureRightPeer
import DGamma.CP5L3R24PairedResidentQueries
import DGamma.CP5L3R24RefineRetainedResolution
import DGamma.CP5L3R24ResidentPeer
import DGamma.CP5O20GlobalActivationHistorySpike
import DGamma.Metatheory
import Data.List.Elem
import Decidable.Equality

%default total
%unbound_implicits off

||| Refine the original R23 queries on their supplied paired scan. Each
||| upgrade uses the unaltered final generation scan on the queried side.
public export
0 l3r24A9RefinePairedQueries :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {mapping : RegistrationGenerationBijection name} ->
  {initial, finalL, finalR : SystemState name key value world error} ->
  {left : Transitions initial finalL} -> {right : Transitions initial finalR} ->
  {leftEnd, rightEnd : RegistrationIndexState name} ->
  (scans : L3R22PairedNativeScan nameEq mapping Z emptyRegistrationIndex left leftEnd Z emptyRegistrationIndex right rightEnd [] []) ->
  GeneratedOrchestrationMatched name key world error value nameEq left right mapping ->
  AlignedTransitions name key world error value nameEq keyEq left ->
  AlignedTransitions name key world error value nameEq keyEq right ->
  L3R23PairedLiveQueries scans -> L3R24PairedResidentQueries scans
l3r24A9RefinePairedQueries {leftEnd} {rightEnd} scans a9 alignedL alignedR (queryL, queryR) =
  case l3r23NativeGenerationProjection (nativeLeft scans) of
    (_ ** scannedL) => case l3r23NativeGenerationProjection (nativeRight scans) of
      (_ ** scannedR) =>
        ( \child, stamp, found => l3r24RefineRetainedResolution
            (\_, stamped, (peer ** (member, (matched ** residence))) =>
              (peer ** (member, matched,
                l3r24A9EnsureRightPeer {leftEnd} {rightEnd} a9 alignedR scannedL child stamp found stamped matched residence)))
            (queryL child stamp found),
          \child, stamp, found => l3r24RefineRetainedResolution
            (\_, stamped, (peer ** (member, (matched ** residence))) =>
              (peer ** (member, matched,
                l3r24A9EnsureLeftPeer {leftEnd} {rightEnd} a9 alignedL scannedR child stamp found stamped matched residence)))
            (queryR child stamp found) )

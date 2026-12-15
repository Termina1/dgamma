module DGamma.CP5L3R40ResultVestigialAgreement

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R22PairedNativeScan
import DGamma.CP5L3R22ProjectPairedScan
import DGamma.CP5L3R40VestigialScanTransfer
import Decidable.Equality

%default total
%unbound_implicits off

||| At the selected left key, compare the input tree with the actual tree
||| carried by the returned result. The inverse transfer turns an input
||| non-vestigial query into a non-vestigial query on that result.
public export
0 l3r40ResultVestigialAgreement :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {protocol : RegistrationProtocol key value world error} ->
  {initial, endL, endR : SystemState name key value world error} ->
  {tapeL : Transitions initial endL} -> {tapeR : Transitions initial endR} ->
  (inputs : SameOrchestrationModuloGenerated nameEq keyEq tapeL tapeR) ->
  (result : ConfluenceResult name key world error value protocol nameEq keyEq tapeL tapeR
    (generatedGenerationBijection inputs) (currentNameBijection (endpointRenaming inputs))) ->
  (actor : name) ->
  ( VestigialEndpointGeneration name key world error value nameEq keyEq
      (leftFinalGenerations (generatedRegistrationTree inputs))
      (leftDeletedGenerations (generatedRegistrationTree inputs)) actor endL ->
    VestigialEndpointGeneration name key world error value nameEq keyEq
      (leftFinalGenerations (finalRegistrationCorrespondence result))
      (leftDeletedGenerations (finalRegistrationCorrespondence result)) actor endL,
    VestigialEndpointGeneration name key world error value nameEq keyEq
      (leftFinalGenerations (finalRegistrationCorrespondence result))
      (leftDeletedGenerations (finalRegistrationCorrespondence result)) actor endL ->
    VestigialEndpointGeneration name key world error value nameEq keyEq
      (leftFinalGenerations (generatedRegistrationTree inputs))
      (leftDeletedGenerations (generatedRegistrationTree inputs)) actor endL )
l3r40ResultVestigialAgreement inputs result actor =
  case (l3r22ProjectPairedScan (generationTraceCorrespondence (generatedRegistrationTree inputs)),
        l3r22ProjectPairedScan (generationTraceCorrespondence (finalRegistrationCorrespondence result))) of
    (inScans, outScans) =>
      ( l3r40VestigialScanTransfer (nativeLeft inScans) (nativeLeft outScans) actor,
        l3r40VestigialScanTransfer (nativeLeft outScans) (nativeLeft inScans) actor )

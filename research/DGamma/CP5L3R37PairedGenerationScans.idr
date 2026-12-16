module DGamma.CP5L3R37PairedGenerationScans

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5L3R22PairedNativeScan
import DGamma.CP5L3R22ProjectPairedScan
import DGamma.CP5L3R23NativeGenerationProjection
import Decidable.Equality

%default total
%unbound_implicits off

||| Read both exact empty-origin scans from this CP3 tree's own projection.
||| No equality between scanner proofs or recomputed endpoint index is used.
public export
0 l3r37PairedGenerationScans :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {history : RegistrationGenerationBijection name} ->
  {initial, endL, endR : SystemState name key value world error} ->
  {tapeL : Transitions initial endL} -> {tapeR : Transitions initial endR} ->
  (tree : RegistrationCorrespondenceByGeneration nameEq history tapeL tapeR) ->
  ((lastL : Nat ** GenerationTraceScan nameEq Z [] tapeL lastL (leftFinalGenerations tree)),
   (lastR : Nat ** GenerationTraceScan nameEq Z [] tapeR lastR (rightFinalGenerations tree)))
l3r37PairedGenerationScans tree = case l3r22ProjectPairedScan (generationTraceCorrespondence tree) of
  paired => (l3r23NativeGenerationProjection (nativeLeft paired), l3r23NativeGenerationProjection (nativeRight paired))

module DGamma.CP5L3R67ClosingFromPortable

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R22PairedNativeScan
import DGamma.CP5L3R22ProjectPairedScan
import DGamma.CP5L3R23ClosingCut
import DGamma.CP5L3R43ParentAtBirth
import DGamma.CP5L3R43PortableStaticCriterion
import DGamma.CP5L3R67AtClosingBirths
import DGamma.CP5L3R67PortableReadAtClosing
import DGamma.CP5L3R67SelectedBirths
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| Necessity at the R37 selection, not just at the witness picked by R43.
||| No equality of the two records, birth occurrences, or scan proofs is used.
public export
0 l3r67ClosingFromPortable :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {initial, endL, endR : SystemState name key value world error} ->
  {tapeL : Transitions initial endL} -> {tapeR : Transitions initial endR} ->
  (inputs : SameOrchestrationModuloGenerated nameEq keyEq tapeL tapeR) ->
  AlignedTransitions name key world error value nameEq keyEq tapeL ->
  AlignedTransitions name key world error value nameEq keyEq tapeR ->
  {actorL, actorR : name} -> (births : L3R67SelectedBirths inputs actorL actorR) ->
  L3R43PortableStaticCriterion inputs actorL actorR -> L3R67AtClosingBirths births
l3r67ClosingFromPortable inputs alignedL alignedR births portable cutL cutR =
  case l3r22ProjectPairedScan (generationTraceCorrespondence (generatedRegistrationTree inputs)) of
    scans => trans (cong (generationForward (generatedGenerationBijection inputs))
      (sym (l3r67PortableReadAtClosing (nativeLeft scans) alignedL (nativeBirthL portable) (parentReadL portable)
        (nativeCurrentL portable) cutL (selectedCurrentL births))))
      (trans (nativeParentImage portable)
        (l3r67PortableReadAtClosing (nativeRight scans) alignedR (nativeBirthR portable) (parentReadR portable)
          (nativeCurrentR portable) cutR (selectedCurrentR births)))

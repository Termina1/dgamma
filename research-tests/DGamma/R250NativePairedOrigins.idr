module DGamma.R250NativePairedOrigins

import DGamma.Core
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.Metatheory
import DGamma.R45BareDiamondDisciplineCounterexamplePositive
import DGamma.R250NativeCuts
import DGamma.R250PairedTape
import Data.List
import Data.Nat
import Decidable.Equality
import DGamma.R250NativeActionOrigin
import DGamma.R250NativeBirthFacts
import DGamma.R250GeneratedFromHit

%default total
%unbound_implicits off

||| An authentic right-to-left occurrence map between the independently
||| executed native tapes. It preserves physical tags and the genuine
||| generated stamp, but is not a certified operational permutation.
public export
0 r250NativePairedOrigins : ActionRegistrationReplayCorrespondence Nat R45Key Unit String R45Value
  (r250PairedTape False) (r250PairedTape True)
r250NativePairedOrigins = MkActionRegistrationReplayCorrespondence identityRegistrationGenerationBijection
  (\hit => fst (r250NativeActionOrigin hit)) (\hit => fst (snd (r250NativeActionOrigin hit)))
  (\birth => fst (convert birth)) (\birth => snd (convert birth)) stamp
  where
    0 convert : {child, parent : Nat} -> {component : Component R45Key R45Value Unit String} ->
      (birth : LocatedGeneratedRegistration child parent component (r250PairedTape True)) ->
      (source : LocatedGeneratedRegistration child parent component (r250PairedTape False) **
        generatedRegistrationActionOccurrence source = fst (r250NativeActionOrigin (generatedRegistrationActionOccurrence birth)))
    convert birth = r250GeneratedFromHit (fst (r250NativeActionOrigin (generatedRegistrationActionOccurrence birth)))

    0 stamp : {child, parent : Nat} -> {component : Component R45Key R45Value Unit String} ->
      (birth : LocatedGeneratedRegistration child parent component (r250PairedTape True)) ->
      registrationGeneration (fst (convert birth)) = registrationGeneration birth
    stamp {child} birth = cong (MkRegistrationGeneration child)
      (trans (fst (r250NativeBirthFacts False (fst (convert birth)))) (sym (fst (r250NativeBirthFacts True birth))))

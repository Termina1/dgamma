module DGamma.R250NativeSupportedOrigin

import DGamma.Core
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.Metatheory
import DGamma.R45BareDiamondDisciplineCounterexamplePositive
import DGamma.R250NativeCuts
import DGamma.R250PairedTape
import Data.List
import Decidable.Equality
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.R250PairedBirth
import DGamma.R250ChildSupport
import DGamma.R250NativePairedOrigins

%default total
%unbound_implicits off

||| The actual right-native birth is supported, and its authentic
||| origin on the other native tape has the registered stamp 3@4.
public export
0 r250NativeSupportedOrigin :
  (registrationGeneration (replayGeneratedRegistrationOrigin r250NativePairedOrigins (fst (r250PairedBirth True))) =
      MkRegistrationGeneration 3 4,
   isSupported @{r45NameEq} @{r45KeyEq} 3 (r250Cut 12) = True)
r250NativeSupportedOrigin =
  (trans (replayGeneratedOrdinalPreserved r250NativePairedOrigins (fst (r250PairedBirth True)))
     (snd (r250PairedBirth True)),
   snd (snd r250ChildSupport))

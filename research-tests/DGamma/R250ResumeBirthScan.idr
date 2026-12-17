module DGamma.R250ResumeBirthScan

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5RawClosingRankSpike
import DGamma.R45BareDiamondDisciplineCounterexamplePositive
import DGamma.R249ScanGenerationStableTails
import DGamma.R250NativeCuts
import DGamma.R250PairedTape
import DGamma.R250PairedBirth
import DGamma.R250BirthTails
import DGamma.R250LifecycleRead
import Decidable.Equality

%default total
%unbound_implicits off

||| Independently scan both actual post-birth tails from a common incoming
||| index. The scans preserve its live map, but may open other activations
||| at different ordinals. The caller must compute the true incoming index.
public export
0 r250ResumeBirthScan : (ordinal : Nat) -> (index : RegistrationIndexState Nat) ->
  (leftResult : RegistrationIndexState Nat ** rightResult : RegistrationIndexState Nat **
    (RegistrationTraceCorrespondence r45NameEq identityRegistrationGenerationBijection ordinal index
      (afterRegistration (fst (r250PairedBirth False))) leftResult
      ordinal index (afterRegistration (fst (r250PairedBirth True))) rightResult [] [],
     indexedLiveGenerations leftResult = indexedLiveGenerations index,
     indexedLiveGenerations rightResult = indexedLiveGenerations index,
     ExternalRootBirthCorrespondence identityRegistrationGenerationBijection
      ordinal (afterRegistration (fst (r250PairedBirth False)))
      ordinal (afterRegistration (fst (r250PairedBirth True)))))
r250ResumeBirthScan ordinal index = r249ScanGenerationStableTails r45NameEq
  (afterRegistration (fst (r250PairedBirth False))) (afterRegistration (fst (r250PairedBirth True)))
  ordinal ordinal index index (noInsert False) (noRemove False) (noInsert True) (noRemove True)
  where
    0 noInsert : (side : Bool) -> (offset, actor : Nat) -> (parent : Parent Nat) ->
      (component : Component R45Key R45Value Unit String) ->
      rawClosingActionAt Nat R45Key Unit String R45Value offset (afterRegistration (fst (r250PairedBirth side))) =
        Just (OInsert actor parent component) -> Void
    noInsert side offset actor parent component read =
      case r250LifecycleRead (fst (r250BirthTails side)) offset (OInsert actor parent component) read of Refl impossible

    0 noRemove : (side : Bool) -> (offset, actor : Nat) ->
      rawClosingActionAt Nat R45Key Unit String R45Value offset (afterRegistration (fst (r250PairedBirth side))) =
        Just (ORemove actor) -> Void
    noRemove side offset actor read =
      case r250LifecycleRead (fst (r250BirthTails side)) offset (ORemove actor) read of Refl impossible

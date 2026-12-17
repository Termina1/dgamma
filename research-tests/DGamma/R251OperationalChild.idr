module DGamma.R251OperationalChild

import DGamma.CP3
import DGamma.CP5ConfluenceCanonicalSortSpike
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5O19SurfaceSpike
import DGamma.Calculus
import DGamma.R246OperationalFinite
import DGamma.R246TypedForwardReadback
import DGamma.R250NativeCuts
import DGamma.R250PairedInputs
import DGamma.R250PairedTape
import DGamma.R251CanonicalSourceChild
import DGamma.R251NativeCapital
import DGamma.R251NativeMappedSupports
import DGamma.R45BareDiamondDisciplineCounterexamplePositive

%default total
%unbound_implicits off

||| Follow the authentic source-canonical Child3 occurrence forward through
||| the exact finite operational derivation. The birth lives on the returned
||| trace, with a readback to its source position, not a guessed target stamp.
public export
0 r251OperationalChild :
  (operational : CertifiedOperationalCanonicalPermutation Nat R45Key Unit String R45Value r45Protocol r45NameEq r45KeyEq
    (r250PairedTape False) (r250PairedTape True) (fst r250PairedInputs)
    (r251NativeCapital False) (r251NativeCapital True) r251NativeMappedSupports) ->
  (birth : LocatedGeneratedRegistration 3 0 r45Child (operationalTargetTrace operational) **
    locatedActionOrdinal (replayActionOrigin
      (finiteDerivationOccurrenceCorrespondence (r246OperationalFinite (selectedPermutationRealized operational)))
      (generatedRegistrationActionOccurrence birth)) =
    locatedActionOrdinal (generatedRegistrationActionOccurrence (fst r251CanonicalSourceChild)))
r251OperationalChild operational = convert
  (r246TypedForwardReadback (r246OperationalFinite (selectedPermutationRealized operational))
    (generatedRegistrationActionOccurrence (fst r251CanonicalSourceChild)))
  where
    0 convert : {final : SystemState Nat R45Key R45Value Unit String} ->
      {target : Transitions (r250Cut 0) final} ->
      {readOrigin, readTag, readUnique : LocatedActionOccurrence (OInsert 3 (ChildOf 0) r45Child) target -> Type} ->
      (witness : (hit : LocatedActionOccurrence (OInsert 3 (ChildOf 0) r45Child) target **
        (readOrigin hit, readTag hit, readUnique hit))) ->
      (birth : LocatedGeneratedRegistration 3 0 r45Child target **
        readOrigin (generatedRegistrationActionOccurrence birth))
    convert (MkLocatedActionOccurrence before afterState leading edge tail action split ** (origin, _, _)) =
      (MkLocatedGeneratedRegistration before afterState leading edge tail action split ** origin)

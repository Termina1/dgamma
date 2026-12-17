module DGamma.R251SelectedCanonical

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5O19SurfaceSpike
import DGamma.R45BareDiamondDisciplineCounterexamplePositive
import DGamma.R250NativeCuts
import DGamma.R250PairedTape
import DGamma.R250PairedInputs
import DGamma.R251ReadJust
import DGamma.R251NativeCapital
import DGamma.R251NativeMappedSupports
import DGamma.R251CanonicalLegacySelection
import DGamma.R251CanonicalLegacySuccess
import Data.Maybe

%default total
%unbound_implicits off

||| The canonical selector's own positive return and exact Just equation.
||| Its operational target remains a field, not the independent right leg.
public export
0 r251SelectedCanonical :
  (returned : CertifiedOperationalCanonicalPermutation Nat R45Key Unit String R45Value r45Protocol r45NameEq r45KeyEq
    (r250PairedTape False) (r250PairedTape True) (fst r250PairedInputs)
    (r251NativeCapital False) (r251NativeCapital True) r251NativeMappedSupports **
    r251CanonicalLegacySelection = Just returned)
r251SelectedCanonical = r251ReadJust r251CanonicalLegacySelection r251CanonicalLegacySuccess

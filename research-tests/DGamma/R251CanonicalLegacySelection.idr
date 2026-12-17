module DGamma.R251CanonicalLegacySelection

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5ConfluenceCanonicalSortSpike
import DGamma.CP5O19SurfaceSpike
import DGamma.R45BareDiamondDisciplineCounterexamplePositive
import DGamma.R248SelectLegacyCanonicalAdjacent
import DGamma.R250NativeCuts
import DGamma.R250PairedTape
import DGamma.R250PairedInputs
import DGamma.R250PairedUnique
import DGamma.R251NativeCapital
import DGamma.R251NativeMappedSupports

%default total
%unbound_implicits off

||| Run the canonical selector on the two built original capitals. The
||| right capital specifies the desired order, never the replayed trace.
public export
0 r251CanonicalLegacySelection :
  Maybe (CertifiedOperationalCanonicalPermutation Nat R45Key Unit String R45Value r45Protocol r45NameEq r45KeyEq
    (r250PairedTape False) (r250PairedTape True) (fst r250PairedInputs)
    (r251NativeCapital False) (r251NativeCapital True) r251NativeMappedSupports)
r251CanonicalLegacySelection = r248SelectLegacyCanonicalAdjacent r45Protocol r45NameEq r45KeyEq
  (fst r250PairedInputs) (r251NativeCapital False) (r251NativeCapital True) r251NativeMappedSupports (r250PairedUnique False)

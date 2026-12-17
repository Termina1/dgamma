module DGamma.R251CanonicalLegacySuccess

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5O19SurfaceSpike
import DGamma.R45BareDiamondDisciplineCounterexamplePositive
import DGamma.R248SelectLegacyCanonicalAdjacent
import DGamma.R249CanonicalSelectionTransfersSuccess
import DGamma.R250NativeCuts
import DGamma.R250PairedTape
import DGamma.R250PairedInputs
import DGamma.R250PairedUnique
import DGamma.R251NativeCapital
import DGamma.R251NativeMappedSupports
import DGamma.R251CanonicalLegacySelection
import DGamma.R251CanonicalInnerSuccess
import Data.Maybe

%default total
%unbound_implicits off

||| Propagate the actual inner checker success to the canonical selector.
public export
0 r251CanonicalLegacySuccess : isJust r251CanonicalLegacySelection = True
r251CanonicalLegacySuccess = r249CanonicalSelectionTransfersSuccess r45Protocol r45NameEq r45KeyEq
  (fst r250PairedInputs) (r251NativeCapital False) (r251NativeCapital True) r251NativeMappedSupports
  (r250PairedUnique False) r251CanonicalInnerSuccess

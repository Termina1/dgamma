module DGamma.R257R251SemanticSelected

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5ConfluenceCanonicalSortSpike
import DGamma.CP5O19SurfaceSpike
import DGamma.R45BareDiamondDisciplineCounterexamplePositive
import DGamma.R250NativeCuts
import DGamma.R250PairedInputs
import DGamma.R250PairedTape
import DGamma.R250PairedUnique
import DGamma.R251NativeCapital
import DGamma.R251NativeMappedSupports
import DGamma.R251ReadJust
import DGamma.R257CertifiedSemanticCanonical
import DGamma.R257R251SemanticSuccess
import DGamma.R257SelectSemanticCanonicalRoute
import DGamma.R257SemanticCanonicalChoice
import Data.Maybe

%default total
%unbound_implicits off

||| Read the exact successful value of the new mapped canonical selector.
public export
0 r257R251SemanticSelected :
  (returned :
    (choice : R257SemanticCanonicalChoice Nat R45Key Unit String R45Value r45Protocol r45NameEq r45KeyEq
      (fst r250PairedInputs) (r251NativeCapital False) (r251NativeCapital True) (r250PairedUnique False) **
     certified : CertifiedOperationalCanonicalPermutation Nat R45Key Unit String R45Value r45Protocol r45NameEq r45KeyEq
       (r250PairedTape False) (r250PairedTape True) (fst r250PairedInputs)
       (r251NativeCapital False) (r251NativeCapital True) r251NativeMappedSupports **
     r257CertifiedSemanticCanonical r251NativeMappedSupports choice = certified) **
   r257SelectSemanticCanonicalRoute r45Protocol r45NameEq r45KeyEq (fst r250PairedInputs)
      (r251NativeCapital False) (r251NativeCapital True) r251NativeMappedSupports (r250PairedUnique False) = Just returned)
r257R251SemanticSelected = r251ReadJust (r257SelectSemanticCanonicalRoute r45Protocol r45NameEq r45KeyEq
  (fst r250PairedInputs) (r251NativeCapital False) (r251NativeCapital True) r251NativeMappedSupports (r250PairedUnique False))
  r257R251SemanticSuccess

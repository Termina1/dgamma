module DGamma.CP5L3R44R21AllNameStatic

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R7CheckedWord
import DGamma.CP5L3R7CheckedWordCapital
import DGamma.CP5L3R7FixtureKey
import DGamma.CP5L3R7SiblingRenamings
import DGamma.CP5L3R21FixedMaps
import DGamma.CP5L3R21RetainedReach
import DGamma.CP5L3R21RetainedWord
import DGamma.CP5L3R21SameInputs
import DGamma.CP5L3R41StaticDisposition
import DGamma.CP5L3R43PortableAllNameStatic
import DGamma.CP5L3R44R21Demand
import Data.List
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| Actually consume R43 static sufficiency at the fixed R21 input and
||| its aligned original empty-origin tapes. The result is only static.
public export
0 l3r44R21AllNameStatic : (selected : Nat) -> L3R41StaticDisposition (DPair.fst l3r21SameInputs)
  selected (renameForward (currentNameBijection (endpointRenaming (DPair.fst l3r21SameInputs))) selected)
l3r44R21AllNameStatic selected = l3r43PortableAllNameStatic (DPair.fst l3r21SameInputs) Refl
  (fst (l3r7CheckedWordCapital (DPair.snd (DPair.snd (l3r21RetainedReach False)))))
  (fst (l3r7CheckedWordCapital (DPair.snd (DPair.snd (l3r21RetainedReach True)))))
  l3r44R21Demand selected

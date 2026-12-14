module DGamma.R248R189SelectedLegacyAdjacent

import DGamma.Core
import DGamma.Calculus
import DGamma.CalculusChecks
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP3
import DGamma.CP5O19SurfaceSpike
import DGamma.CP5O19OriginalBlockClassSpike
import DGamma.CP5RankedEarlyApplicabilitySpike
import DGamma.R224LegacySyntax
import DGamma.R45BareDiamondDisciplineCounterexamplePositive
import DGamma.R228R182State
import DGamma.R228R182Capital
import DGamma.R228R182Blocks
import DGamma.R228R189LegacyTwin
import DGamma.R247SupportWordDecision
import DGamma.R248FindAdjacentOrderSwap
import DGamma.R248SwapOrderWitness
import DGamma.R248CheckNoGeneratedChild
import DGamma.R248CheckSwapSafety
import DGamma.R248CheckLegacyBlocks
import DGamma.R248SelectLegacyAdjacent
import Data.List
import Data.List.Elem
import Data.Maybe
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| Actually select and execute the single nontrivial order change on the
||| historical six-edge R189 source. No pre-built safety or permutation
||| witness is used by this call. This is native, not two canonical capitals.
public export
0 r248R189SelectedLegacyAdjacent :
  isJust (r248SelectLegacyAdjacent r45Protocol r45NameEq r45KeyEq [0,1] [1,0]
    (restoredIndependentTrace False) restoredIndependentDecomposition restoredIndependentBundle restoredIndependentUnique) = True
r248R189SelectedLegacyAdjacent = Refl

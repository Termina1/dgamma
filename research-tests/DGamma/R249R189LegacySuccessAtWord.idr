module DGamma.R249R189LegacySuccessAtWord

import DGamma.Core
import DGamma.Calculus
import DGamma.CalculusChecks
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP3
import DGamma.CP5O19SurfaceSpike
import DGamma.CP5UniqueRawNameInsertions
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

||| The restricted native selection succeeds from its actual syntax and
||| safety checks; it does not depend on which sound uniqueness proof is
||| passed to the replay after those checks.
public export
0 r249R189LegacySuccessAtWord :
  (desired : List Nat) -> desired = [1,0] ->
  (unique : UniqueRawNameInsertions Nat R45Key Unit String R45Value r45NameEq r45KeyEq (restoredIndependentTrace False)) ->
  isJust (r248SelectLegacyAdjacent r45Protocol r45NameEq r45KeyEq [0,1] desired
    (restoredIndependentTrace False) restoredIndependentDecomposition restoredIndependentBundle unique) = True
r249R189LegacySuccessAtWord _ Refl unique = Refl

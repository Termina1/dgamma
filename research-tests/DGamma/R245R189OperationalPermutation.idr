module DGamma.R245R189OperationalPermutation

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.Metatheory
import DGamma.CP5O19SurfaceSpike
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.R45BareDiamondDisciplineCounterexamplePositive
import DGamma.R228R182State
import DGamma.R228R182Capital
import DGamma.R228R182Blocks
import DGamma.R228R189LegacyTwin
import Decidable.Equality

%default total
%unbound_implicits off

||| The supported R189 twin realizes its actual [0,1] -> [1,0] step and
||| supplies the reached decomposition/bundle to Done on the exact tape.
||| No pure list certificate is used in place of operational data, no
||| second history is selected, and frozen CrossTrace is not imported.
public export
0 r245R189OperationalPermutation :
  OperationalActorPermutation Nat R45Key Unit String R45Value r45Protocol r45NameEq r45KeyEq
    (ActorPermutationStep restoredSwapZeroOne ActorPermutationDone)
    (restoredIndependentTrace False) restoredIndependentDecomposition restoredIndependentBundle
    (blockSwapTrace restoredR189Supported)
r245R189OperationalPermutation = OperationalActorStep restoredSwapZeroOne ActorPermutationDone
  restoredIndependentDecomposition restoredIndependentBundle restoredIndependentSafety restoredR189Supported
  (OperationalActorDone (blockSwapBlocks restoredR189Supported) (blockSwapPremises restoredR189Supported))

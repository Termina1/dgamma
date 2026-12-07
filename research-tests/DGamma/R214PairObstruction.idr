module DGamma.R214PairObstruction

import DGamma.Calculus
import DGamma.CalculusChecks
import DGamma.CP3
import DGamma.Metatheory
import DGamma.Section3Example
import DGamma.R174O17ProvisionProtocol
import DGamma.R213RegistrationSpine
import DGamma.R213TwoProvisionPlan
import DGamma.R213TwoProvisionBlocks
import DGamma.R213TwoProvisionSanction
import DGamma.CP5O19SurfaceSpike
import DGamma.CP5O19WholeRootObstructionSpike
import Data.List
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

||| Conditional obstruction for the exact original order [4,0] -> [0,4],
||| not for arbitrary tails, a different fixture, or a proposed target trace.
public export
0 r214PairDeniesOperationalGivenIndependent :
  (independent : TraceIndependent Nat ToyKey ToyRuntime String ToyValue (the (DecEq ToyKey) %search) (licensedTrace r213PairPlan)) ->
  Not (OperationalAdjacentBlockSwap Nat ToyKey ToyRuntime String ToyValue r174ProvisionProtocol
    (the (DecEq Nat) %search) (the (DecEq ToyKey) %search) r213PairSwap
    (licensedTrace r213PairPlan) r213PairDecomposition (r213PairBundleGivenIndependent independent)
    (r213PairSafetyGivenIndependent independent))
r214PairDeniesOperationalGivenIndependent independent actual =
  o19WholeNoTwoNonemptyForcedTails
    (blockSwapWholeDerivation actual) r213PairUnique
    (licensedTrace r213PairLeftCore) (licensedTrace r213PairLeftTail) Refl
    (snd r213PairLeftGrammar) (LTESucc LTEZero)
    (licensedTrace r213PairRightCore) (licensedTrace r213PairRightTail) Refl
    (snd r213PairRightGrammar) (LTESucc LTEZero)

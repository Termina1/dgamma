module DGamma.R235OriginalSelectionSafety

import DGamma.Calculus
import DGamma.CalculusChecks
import DGamma.Coeffects
import DGamma.CP3
import DGamma.Metatheory
import DGamma.CP4DeletionBoundaryDeleted
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5O19SurfaceSpike
import DGamma.CP5RankedEarlyApplicabilitySpike
import DGamma.Section3Example
import DGamma.R174O17ProvisionProtocol
import DGamma.R174O17ProvisionCollisionCandidate
import DGamma.R213RegistrationSpine
import DGamma.R213TwoProvisionPlan
import DGamma.R213TwoProvisionBlocks
import DGamma.R213TwoProvisionSanction
import DGamma.R214bPairClosed
import DGamma.R231Cut16Body
import DGamma.R231Cut16Sanction
import DGamma.R232ForcedTailExtension
import DGamma.R233PairSelection
import DGamma.R234OriginalDisposal
import Data.List
import Data.List.Elem
import Data.Maybe
import Data.Nat
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| Retain the successful value together with its exact origin at the old
||| nomination. There is no comparison with a historical end-18 selection.
public export
0 r235Clip16Picked :
  (picked : OriginalPairReselection Nat ToyKey ToyRuntime String ToyValue (the (DecEq Nat) %search)
    (the (DecEq ToyKey) %search) 4 0 (licensedTrace r213PairPlan) cut16NominalDecomposition **
   r234ReselectOriginalPair (the (DecEq Nat) %search) (the (DecEq ToyKey) %search)
     4 0 (actorDistinct r213PairSwap) (licensedTrace r213PairPlan) cut16NominalDecomposition
     (licensedAlignment r213PairPlan) = Just picked)
r235Clip16Picked = keep (r234ReselectOriginalPair (the (DecEq Nat) %search) (the (DecEq ToyKey) %search)
  4 0 (actorDistinct r213PairSwap) (licensedTrace r213PairPlan) cut16NominalDecomposition
  (licensedAlignment r213PairPlan)) ItIsJust
  where
    0 keep : {a : Type} -> (observed : Maybe a) -> IsJust observed -> (picked : a ** observed = Just picked)
    keep (Just picked) ItIsJust = (picked ** Refl)

module DGamma.R220TrivialAmbientNonVacuity

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP5TrivialAmbient
import DGamma.Metatheory
import DGamma.R174O17ProvisionProtocol
import DGamma.R213LocalRowMaps
import DGamma.R213RegistrationSpine
import DGamma.R213TwoProvisionPlan
import DGamma.R214PairRuntime
import DGamma.R220BATrajectory
import DGamma.R220OrderFreeInputs
import DGamma.R221PairReadBA
import DGamma.R221PairReadLogic
import DGamma.Section3Example
import Decidable.Equality

%default total
%unbound_implicits off

0 rowPreservesAmbient : {actor : Nat} ->
  {effect : PartialEffectMap Nat ToyKey ToyValue ToyRuntime} ->
  TotalRowMap Nat ToyKey ToyRuntime ToyValue actor effect -> PreservesAmbient effect
rowPreservesAmbient rows origin output runs =
  case rowResult rows origin of
    (observed ** (exact, unchanged, _, _)) =>
      case trans (sym exact) runs of Refl => unchanged

||| The AB original leaves ambient unchanged on the entire generated monoid,
||| not only at the two reached Finish cuts. The world type is still ToyRuntime.
export
0 pairABNoAmbientWrites : TraceNoAmbientWrites pairAB
pairABNoAmbientWrites actor generator origin output runs =
  case r214PairGeneratorReset actor generator of
    RuntimeIdle evaluate => case trans (sym (evaluate origin)) runs of Refl => Refl
    RuntimeClear _ evaluate => case trans (sym (evaluate origin)) runs of Refl => Refl

||| The BA original uses its own actual edge reads, not a transported AB law.
export
0 pairBANoAmbientWrites : TraceNoAmbientWrites pairBA
pairBANoAmbientWrites actor generator =
  rowPreservesAmbient (r221PairGeneratorRows r221BAActualReadSpine actor generator)

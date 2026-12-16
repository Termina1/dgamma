module DGamma.R220NormalFormInputs

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5NativeEpisodeAlignment
import DGamma.CP5NativeReplayFromTrace
import DGamma.R174O17ProvisionProtocol
import DGamma.R213RegistrationSpine
import DGamma.R213TwoProvisionPlan
import DGamma.R214PairRuntime
import DGamma.R220BATrajectory
import DGamma.R220OrderFreeInputs
import DGamma.R220PairInputCorrespondence
import DGamma.R220PairUnique
import DGamma.R221PairReadBA
import DGamma.Section3Example
import Decidable.Equality

%default total
%unbound_implicits off

||| Use the same native hypotheses as licensedPairLeafPrunedConfluence.
||| The generated-control evidence pairs occurrences at their current birth
||| stamps; their physically reversed order is not upgraded to strict A9.
export
0 licensedPairNormalFormInputs : NativeEpisodeInputs r174ProvisionProtocol pairInputs
licensedPairNormalFormInputs =
  case r220ReachedHealth of
    (wf, empty, _, quietAB, goodAB, _, quietBA, goodBA, totalAB, totalBA) =>
      case r220ReachedDiscipline of
        (alignBA, disciplineBA, _) => MkNativeEpisodeInputs
          (nativeReplayFromTrace pairNames pairKeys r174ProvisionProtocol pairAB
            (licensedAlignment r213PairPlan) r213PairDiscipline wf empty quietAB goodAB totalAB r214PairIndependent)
          (nativeReplayFromTrace pairNames pairKeys r174ProvisionProtocol pairBA
            alignBA disciplineBA wf empty quietBA goodBA totalBA r221BAIndependent)
          pairUniqueAB pairUniqueBA pairControls

module DGamma.L2R33ActivationObservations

import Builtin
import Prelude.Basics
import Prelude.Types
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP3
import DGamma.CP4RuntimeBindings
import DGamma.L2R5Extensional
import DGamma.L2R10OrdinalData
import DGamma.L2R16AnchorStates
import DGamma.L2R27Native
import DGamma.L2R27Program
import DGamma.L2R33ActivationFixture
import DGamma.L2R33ActivationReplay
import Data.DPair
import Data.Fin
import Data.List
import Data.Maybe
import Decidable.Equality

%default total
%unbound_implicits off

||| Compute both predicates on the genuine final original activation cut.
export
0 originalActivationQuiet :
  (quiet @{fst fixtureDictionaries} @{snd fixtureDictionaries} (activationCut 4) = True,
   noFailedFibers (activationCut 4) = True)
originalActivationQuiet = (Refl, Refl)

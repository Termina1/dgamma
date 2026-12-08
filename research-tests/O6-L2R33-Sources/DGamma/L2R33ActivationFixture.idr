module DGamma.L2R33ActivationFixture

import Builtin
import Prelude.Basics
import Prelude.Types
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP3
import DGamma.CP4RuntimeBindings
import DGamma.L2R10OrdinalData
import DGamma.L2R16AnchorStates
import DGamma.L2R27Native
import DGamma.L2R27Program
import DGamma.L2R28InternalSchedules
import Data.List
import Data.Maybe
import Decidable.Equality

%default total
%unbound_implicits off

||| This is stronger than pointwise extensional agreement but only for the
||| two concrete operated pre-extension snapshots. Erased registry proofs
||| and the full SystemState are not equated.
export
0 originalToFalseSnapshot : runtimeSnapshot (registeredState 12) = runtimeSnapshot (controlScheduleState False 5)
originalToFalseSnapshot = Refl

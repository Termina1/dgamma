module DGamma.L2R36OriginalTerminal

import Builtin
import Prelude.Basics
import Prelude.Types
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5RankedEarlyApplicabilitySpike
import DGamma.L2R10OrdinalData
import DGamma.L2R34Native
import DGamma.L2R36SiblingCells
import DGamma.L2R35ObservedOpening
import DGamma.L2R36ReachedCells
import DGamma.L2R36SupportOrder
import Data.List
import Decidable.Equality

%default total
%unbound_implicits off

||| Linearize support at the original extended AB return (not at either
||| the release boundary or the distinct deferred BA return).
export
0 originalTerminalOrder : LinearizesSupport Nat Bool Unit String (\key => Unit)
  (fst fixtureDictionaries) (snd fixtureDictionaries) (earlyApplicationFinal originalNeutralFinish) [0,3,4,5]
originalTerminalOrder = finishedSiblingLinearizes (earlyApplicationFinal originalNeutralFinish) originalFinishedCells

module DGamma.R210RepeatedNativePositionsPositive

import DGamma.Core
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP3
import DGamma.CP5O19PhysicalOriginSpike
import DGamma.R23CorrectedInternalFixturePositive
import DGamma.R210EmptyControlReplayPositive
import Data.Nat
import Data.Maybe
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| Native Retire of an already retired, inactive root is idempotent. Put
||| the identical transition value at two physical coordinates and select
||| both without inspecting its action or tag.
export
0 r210RepeatedRetireSites :
  (step : Transition (r210EmptyState 4) (r210EmptyState 4) **
    (O19PhysicalAt step 0 (MoreTransitions step (MoreTransitions step NoTransitions)),
     O19PhysicalAt step 1 (MoreTransitions step (MoreTransitions step NoTransitions)),
     Not (the Nat 0 = 1)))
r210RepeatedRetireSites = (Fired r23NameEq r23KeyEq (ORetire 2) ORetireTag Refl **
  (PhysicalHead, PhysicalTail PhysicalHead, \same => case same of Refl impossible))

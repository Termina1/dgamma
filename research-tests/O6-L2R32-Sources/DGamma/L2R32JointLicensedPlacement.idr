module DGamma.L2R32JointLicensedPlacement

import Builtin
import Prelude.Basics
import Prelude.Types
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP3
import DGamma.L2R10OrdinalData
import DGamma.L2R16AnchorStates
import DGamma.L2R27Native
import DGamma.L2R27Program
import DGamma.L2R28InternalSchedules
import DGamma.L2R29LinkedSiblingRun
import DGamma.L2R30ReleaseRoutes
import DGamma.L2R30ReleaseBraid
import DGamma.L2R30LicensedBraid
import DGamma.L2R30CertifiedTerminal
import DGamma.L2R32LicensedPlacement
import Data.DPair
import Data.List
import Decidable.Equality

%default total
%unbound_implicits off

||| One scheduler call, its real output, its registration discipline and
||| frozen CP3 placement relative to R27. Quantifying order does not claim
||| that [0,4,5], or any other order, actually linearizes the support.
export
0 registeredALastWithProductionPlacement : (order : List Nat) ->
  (final : SystemState Nat Bool (\key => Unit) Unit String **
   run : Transitions (registeredState 0) final **
   (RegistrationDiscipline registeredProtocol (fst fixtureDictionaries) run,
    DGamma.CP3.CanonicalInputPlacement Nat Bool Unit String (\k => Unit) (fst fixtureDictionaries) (snd fixtureDictionaries)
      (registeredState 12) order registeredRun run))
registeredALastWithProductionPlacement order = case deferredLicensed of
  (destination ** route ** braid) =>
    (destination ** appendTransitions prefixThroughSiblingRetirements (releaseRouteTrace route) **
      (terminalDiscipline (certifyReachedLicensedRoute route braid), licensedALastPlacement order route braid))

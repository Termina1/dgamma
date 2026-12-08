module DGamma.L2R33ExtendedCapital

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
import DGamma.L2R27License
import DGamma.L2R28InternalSchedules
import DGamma.L2R29LinkedSiblingRun
import DGamma.L2R30ReleaseRoutes
import DGamma.L2R30ReleaseBraid
import DGamma.L2R30LicensedBraid
import DGamma.L2R30CertifiedTerminal
import DGamma.L2R33EndpointRelation
import DGamma.L2R33ReachedRegistration
import DGamma.L2R33ReachedCapital
import DGamma.L2R33ActivationFixture
import DGamma.L2R33ActivationReplay
import DGamma.L2R33ReachedActivation
import DGamma.L2R33ActivationLicense
import DGamma.L2R33ActivationObservations
import DGamma.L2R33ActivationPlacement
import DGamma.L2R33BlockObservations
import DGamma.L2R33NativeCoverage
import DGamma.L2R33ParentBlock
import DGamma.L2R33ThreeBlocks
import Data.DPair
import Data.Fin
import Data.List
import Data.List.Elem
import Decidable.Equality

%default total
%unbound_implicits off

||| Equality of these two actual activations' ordered runtime snapshots
||| induces effects/controls agreement, with the original on the left.
0 extendedEndpointsObserved : {0 source : SystemState Nat Bool (\key => Unit) Unit String} ->
  (replayed : LeafActivationReplay source) ->
  RegistryExtensional Nat Bool Unit String (\k => Unit) (fst fixtureDictionaries)
    (activationCut 4) (afterFinish5 (leafReplay replayed))
extendedEndpointsObserved (MkLeafActivationReplay extra _ _ _ exact) = snapshotIntoExtensional (fst fixtureDictionaries)
  (activationCut 4) (afterFinish5 extra) (sym exact)

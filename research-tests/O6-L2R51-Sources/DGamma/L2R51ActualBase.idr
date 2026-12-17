module DGamma.L2R51ActualBase

import Builtin
import Prelude.Basics
import Prelude.Types
import Decidable.Equality
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.L2R10OrdinalData
import DGamma.L2R16AnchorStates
import DGamma.L2R30ReleaseRoutes
import DGamma.L2R34Native
import DGamma.L2R50SiblingContinuation
import DGamma.L2R51RoutedOccurrences

%default total
%unbound_implicits off

||| Consume the occurrence-based routed replay on the real R50 basis.
||| The common ten-edge prefix retains its actual Parent0 iterator stages;
||| their source and target evaluator outcomes agree by literal identity.
public export
0 r44BaseOccurrenceReplay :
  (the (SiblingRouteBasis -> Type) (\base =>
    RelationalReplayCorrespondence Nat Bool Unit String (\key => Unit)
      (appendTransitions siblingPrefix (releaseRouteTrace (originalRelease base)))
      (appendTransitions siblingPrefix (releaseRouteTrace (returnedRelease base))))) r44SiblingBasis
r44BaseOccurrenceReplay = prepared r44SiblingBasis
  where
    0 prepared : (base : SiblingRouteBasis) -> RelationalReplayCorrespondence Nat Bool Unit String (\key => Unit)
      (appendTransitions siblingPrefix (releaseRouteTrace (originalRelease base)))
      (appendTransitions siblingPrefix (releaseRouteTrace (returnedRelease base)))
    prepared base = r97AppendRelationalReplayCorrespondence
      siblingPrefix (releaseRouteTrace (originalRelease base))
      siblingPrefix (releaseRouteTrace (returnedRelease base))
      (identityRelationalReplayCorrespondence siblingPrefix)
      (routedControlAndRootReplay (fst fixtureDictionaries) (snd fixtureDictionaries) ()
        (registry (siblingState 10)) 1 2 (originalRelease base) (returnedRelease base))

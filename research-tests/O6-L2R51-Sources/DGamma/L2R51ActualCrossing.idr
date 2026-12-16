module DGamma.L2R51ActualCrossing

import Builtin
import Prelude.Basics
import Prelude.Types
import Decidable.Equality
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.L2R10OrdinalData
import DGamma.L2R16AnchorStates
import DGamma.L2R30ReleaseRoutes
import DGamma.L2R34Native
import DGamma.L2R50SiblingContinuation
import DGamma.L2R51RouteCrossing

%default total
%unbound_implicits off

||| At original cut 10, consume R50's very two input routes. Both
||| decomposition fields of the result preserve their own root suffix.
public export
0 r44LocatedRemovalCrossing :
  (the (SiblingRouteBasis -> Type) (\base =>
    LocatedReleaseCrossing Nat Bool Unit String (\key => Unit) (fst fixtureDictionaries) (snd fixtureDictionaries) 1 2
      (releaseRouteTrace (originalRelease base)) (releaseRouteTrace (returnedRelease base)))) r44SiblingBasis
r44LocatedRemovalCrossing = use r44SiblingBasis
  where
    0 apart : Not (the Nat 1 = 2)
    apart Refl impossible
    0 use : (base : SiblingRouteBasis) -> LocatedReleaseCrossing Nat Bool Unit String (\key => Unit)
      (fst fixtureDictionaries) (snd fixtureDictionaries) 1 2
      (releaseRouteTrace (originalRelease base)) (releaseRouteTrace (returnedRelease base))
    use base = locateReleaseCrossing (fst fixtureDictionaries) (snd fixtureDictionaries) ()
      (registry (siblingState 10)) 1 2 apart (originalRelease base) (returnedRelease base)

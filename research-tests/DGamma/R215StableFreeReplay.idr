module DGamma.R215StableFreeReplay

import DGamma.Core
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP3
import DGamma.CP5O19SurfaceSpike
import DGamma.CP5O19StableAlignmentSpike
import DGamma.CP5O19StableRootsSpike
import DGamma.CP5O19StableOperationalSpike
import DGamma.CP5O19RootInputSeparationSpike
import DGamma.R23CorrectedInternalFixturePositive
import DGamma.R211ThreeActorCoreReplayPositive
import Data.List
import Data.List.Elem
import Data.Fin
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

export
0 r215ThreeUnique : UniqueActors [the Nat 1,2,3]
r215ThreeUnique = DistinctActor (\member => case member of
  Here impossible
  There later => case later of Here impossible; There absent => absurd absent)
  (DistinctActor (\member => case member of Here impossible; There absent => absurd absent)
    (DistinctActor absurd EmptyActors))

export
0 r215FreeSecond : nativeBlockMarked [1,2,3] (decomposedBlock r211Decomposition) 2 = False
r215FreeSecond = ownedFreeBodyMarksFree [1,2,3] r215ThreeUnique r211Decomposition 2 (There Here)
  (o19ExpandedCoreNoRoot (CoreLifecycleStep _ _ Refl Refl CoreLifecycleEnd))

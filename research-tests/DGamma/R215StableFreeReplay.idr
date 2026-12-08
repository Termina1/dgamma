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

export
0 r215FreeExchange : StableExchange (nativeBlockMarked [1,2,3] (decomposedBlock r211Decomposition)) [1,2,3] [2,1,3]
r215FreeExchange = singleStableExchange
  (bubbleStable (nativeBlockMarked [1,2,3] (decomposedBlock r211Decomposition)) 2 [1,2,3]
    (There Here) r215ThreeUnique {laterBearing = []} (Left r215FreeSecond))
  (bubbleSecondFreeIsOne (nativeBlockMarked [1,2,3] (decomposedBlock r211Decomposition)) 1 2 [3] r215ThreeUnique r215FreeSecond)

||| Share precisely the already sanctioned R211 order token, without
||| comparing erased safety fields or guessing the selected orientation.
export
0 r215FreeExchangePermit :
  Either (nativeBlockMarked [1,2,3] (decomposedBlock r211Decomposition) (actorLeft r211Swap) = False)
         (nativeBlockMarked [1,2,3] (decomposedBlock r211Decomposition) (actorRight r211Swap) = False)
r215FreeExchangePermit = case r215FreeExchange of
  ExchangeFree [] _ _ _ allowed => allowed
  ExchangeFree (_ :: _) _ _ _ _ impossible

||| Actual whole and reached reassembly come from R211's existing native
||| producer on the same sanction and source, not from list interleaving.
export
0 r215StableR211Operational :
  (O19AtMostOneExternalBlock r23NameEq (actorBlockTrace r211Block1) (actorBlockTrace r211Block2),
   OperationalAdjacentBlockSwap Nat R23Key Unit Unit R23Value r23Protocol r23NameEq r23KeyEq
     r211Swap r211Trace r211Decomposition r211Bundle r211Safety)
r215StableR211Operational =
  (nativeSelectedBlocksPermit r23NameEq r23KeyEq r23Protocol r211Trace r211Decomposition
    r215ThreeUnique (MkStableActorSwap r211Swap r215FreeExchangePermit) r211Bundle r211Safety,
   r211Operational)

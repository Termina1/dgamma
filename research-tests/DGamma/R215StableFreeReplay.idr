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

||| Exercise the complete alignment (not just one bubble) with the actual
||| three native marks. This is purely the list plan for this longer order;
||| r215StableR211Operational above proves only its different one-swap case.
export
0 r215FullNativeMarkedAlignment : StablePath
  (nativeBlockMarked [1,2,3] (decomposedBlock r211Decomposition)) [1,2,3] [3,1,2]
r215FullNativeMarkedAlignment = alignStable r23NameEq marked [1,2,3] [3,1,2]
  r215ThreeUnique goalUnique forward backward (trans original (sym target))
  where
    marked : Nat -> Bool
    marked = nativeBlockMarked [1,2,3] (decomposedBlock r211Decomposition)
    0 oneFree : marked 1 = False
    oneFree = ownedFreeBodyMarksFree [1,2,3] r215ThreeUnique r211Decomposition 1 Here
      (o19ExpandedCoreNoRoot (CoreLifecycleStep _ _ Refl Refl CoreLifecycleEnd))
    0 threeFree : marked 3 = False
    threeFree = ownedFreeBodyMarksFree [1,2,3] r215ThreeUnique r211Decomposition 3 (There (There Here))
      (o19ExpandedCoreNoRoot (CoreLifecycleStep _ _ Refl Refl CoreLifecycleEnd))
    0 original : bearingOrder marked [1,2,3] = []
    original = trans (bearingConsFree marked 1 [2,3] oneFree)
      (trans (bearingConsFree marked 2 [3] r215FreeSecond) (bearingConsFree marked 3 [] threeFree))
    0 target : bearingOrder marked [3,1,2] = []
    target = trans (bearingConsFree marked 3 [1,2] threeFree)
      (trans (bearingConsFree marked 1 [2] oneFree) (bearingConsFree marked 2 [] r215FreeSecond))
    0 goalUnique : UniqueActors [the Nat 3,1,2]
    goalUnique = DistinctActor (\member => case member of
      Here impossible
      There later => case later of Here impossible; There absent => absurd absent)
      (DistinctActor (\member => case member of Here impossible; There absent => absurd absent)
        (DistinctActor absurd EmptyActors))
    0 forward : (actor : Nat) -> Elem actor [1,2,3] -> Elem actor [3,1,2]
    forward _ Here = There Here
    forward _ (There later) = case later of
      Here => There (There Here)
      There last => case last of Here => Here; There absent => absurd absent
    0 backward : (actor : Nat) -> Elem actor [3,1,2] -> Elem actor [1,2,3]
    backward _ Here = There (There Here)
    backward _ (There later) = case later of
      Here => Here
      There last => case last of Here => There Here; There absent => absurd absent

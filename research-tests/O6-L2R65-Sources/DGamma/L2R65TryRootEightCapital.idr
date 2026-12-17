module DGamma.L2R65TryRootEightCapital

import Data.DPair
import Data.List
import Data.List.Elem
import Data.Maybe
import Data.Nat
import Decidable.Decidable
import Decidable.Equality
import DGamma.Coeffects
import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5RankedEarlyApplicabilitySpike
import DGamma.L2R10OrdinalData
import DGamma.L2R16AnchorStates
import DGamma.L2R53Publisher
import DGamma.L2R64FalseObserver
import DGamma.L2R65YieldingOwner
import DGamma.L2R65OwnerArrival
import DGamma.L2R65ChildBirth
import DGamma.L2R65OwnerFinished
import DGamma.L2R65ChildRelease
import DGamma.L2R65ReleasedEpisode
import DGamma.L2R65TryAttachedRoot
import DGamma.L2R65RootEightCapital
import DGamma.L2R65ProveRootEightCapital

%default total
%unbound_implicits off

||| Run the post-release birth guard. Only the successful real native
||| result gets the same-tape earliest and ATTACH membership proofs.
export
0 tryRootEightCapital : {start : SystemState Nat Bool (\_ => Unit) Unit String} ->
  {provider : Fiber Nat Bool (\_ => Unit) Unit String} -> (episode : ReleasedEpisode start provider) ->
  Maybe (born : CheckedEarlyApplication Nat Bool Unit String (\_ => Unit) (fst fixtureDictionaries) (snd fixtureDictionaries)
    (MkSystemState (releaseWorld (released episode)) (deleteBinding @{fst fixtureDictionaries} 7 (releaseCells (released episode))))
    (OInsert 8 Root (publishingRoot True)) OInsertTag ** RootEightCapital episode born)
tryRootEightCapital episode = case tryAttachedRoot (released episode) of
  Nothing => Nothing
  Just born => Just (born ** proveRootEightCapital episode born)

module DGamma.L2R66CertifiedRootEight

import Data.DPair
import Data.List
import Data.Maybe
import Decidable.Equality
import DGamma.Coeffects
import DGamma.Calculus
import DGamma.Metatheory
import DGamma.CP4DeletionSelectedForeignOrchestration
import DGamma.CP5RankedEarlyApplicabilitySpike
import DGamma.L2R10OrdinalData
import DGamma.L2R30ReleaseRoutes
import DGamma.L2R53Publisher
import DGamma.L2R64RootFromFresh
import DGamma.L2R65OwnerArrival
import DGamma.L2R65ChildBirth
import DGamma.L2R65OwnerFinished
import DGamma.L2R65ChildRelease
import DGamma.L2R65ReleasedEpisode
import DGamma.L2R66ReleaseTrueFree

%default total
%unbound_implicits off

||| Produce Root8 on the exact licensed Child7 Remove result. Its native
||| insert uses the checked target monitor, observed fresh allocation and
||| now-proved True guard, rather than reducing the old opaque Maybe.
export
0 certifiedRootEight : {start : SystemState Nat Bool (\_ => Unit) Unit String} ->
  {provider : Fiber Nat Bool (\_ => Unit) Unit String} -> (episode : ReleasedEpisode start provider) ->
  (0 absent : lookupFiber {name = Nat} {key = Bool} {world = Unit} {error = String} {value = \_ => Unit}
    @{fst fixtureDictionaries} 8 (deleteBinding @{fst fixtureDictionaries} 7 (releaseCells (released episode))) = Nothing) ->
  (born : CheckedEarlyApplication Nat Bool Unit String (\_ => Unit) (fst fixtureDictionaries) (snd fixtureDictionaries)
    (MkSystemState (releaseWorld (released episode)) (deleteBinding @{fst fixtureDictionaries} 7 (releaseCells (released episode))))
    (OInsert 8 Root (publishingRoot True)) OInsertTag **
    lookupFiber {name = Nat} {key = Bool} {world = Unit} {error = String} {value = \_ => Unit}
      @{fst fixtureDictionaries} 8 (registry (earlyApplicationFinal born)) = Just (freshFiber (publishingRoot True) Root))
certifiedRootEight episode absent =
  case setFreshFromAbsent (fst fixtureDictionaries) 8 (freshFiber (publishingRoot True) Root) (registry afterRemove) absent of
    (applied ** decision) => rootFromFresh (fst fixtureDictionaries) (snd fixtureDictionaries) 8 (publishingRoot True)
      afterRemove valid (releaseTrueFree episode) applied decision
  where
    afterRemove : SystemState Nat Bool (\_ => Unit) Unit String
    afterRemove = MkSystemState (releaseWorld (released episode)) (deleteBinding @{fst fixtureDictionaries} 7 (releaseCells (released episode)))

    0 valid : registryWellFormed @{fst fixtureDictionaries} @{snd fixtureDictionaries} afterRemove = True
    valid = onReleaseHead (\_ => registryWellFormed @{fst fixtureDictionaries} @{snd fixtureDictionaries} afterRemove = True)
      (childRoute (released episode)) (\checked, _ => checkedActionTargetValid (fst fixtureDictionaries) (snd fixtureDictionaries)
        (ORemove 7) (MkSystemState (releaseWorld (released episode)) (releaseCells (released episode))) afterRemove ORemoveTag checked)

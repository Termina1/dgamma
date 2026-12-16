module DGamma.L2R70OwnerEndpointRow

import DGamma.CP3
import DGamma.CP5RankedEarlyApplicabilitySpike
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.L2R10OrdinalData
import DGamma.L2R16AnchorStates
import DGamma.L2R30ReleaseRoutes
import DGamma.L2R34Native
import DGamma.L2R41ReleaseInterpreter
import DGamma.L2R41ReleasePhase
import DGamma.L2R53NativePublisher
import DGamma.L2R53Publisher
import DGamma.L2R53ReadySource
import DGamma.L2R54LastRoot
import DGamma.L2R65ChildBirth
import DGamma.L2R65ChildRelease
import DGamma.L2R65OwnerArrival
import DGamma.L2R65OwnerFinished
import DGamma.L2R65ReleasedEpisode
import DGamma.L2R65YieldingOwner
import DGamma.L2R66CheckedForeignRow
import DGamma.L2R66ReleaseForeignRow
import DGamma.L2R70EndpointForeign
import DGamma.L2R70LifecycleRow
import DGamma.L2R70LiveEndpointRow
import DGamma.Metatheory
import Data.DPair
import Data.Fin
import Data.List
import Data.List.Elem
import Data.List.Quantifiers
import Data.Maybe
import Data.Nat
import Decidable.Decidable
import Decidable.Equality
import Decidable.Equality.Core
import Prelude.Basics
import Prelude.Interfaces

%default total
%unbound_implicits off

||| Read owner6 at its actual Begin, Child7 Insert and Finish. Retain the
||| owner across the child's native removal and the final Root8 insertion.
export
0 ownerEndpointRow : {start : SystemState Nat Bool (\_ => Unit) Unit String} ->
  {provider : Fiber Nat Bool (\_ => Unit) Unit String} -> (episode : ReleasedEpisode start provider) ->
  (born : CheckedEarlyApplication Nat Bool Unit String (\_ => Unit) (fst fixtureDictionaries) (snd fixtureDictionaries)
    (MkSystemState (releaseWorld (released episode)) (deleteBinding @{fst fixtureDictionaries} 7 (releaseCells (released episode))))
    (OInsert 8 Root (publishingRoot True)) OInsertTag) ->
  LiveEndpointRow (earlyApplicationFinal born) 6 Root yieldingOwner
ownerEndpointRow episode born = case lifecycleRow (fst fixtureDictionaries) (snd fixtureDictionaries)
  (LBegin 6) LBeginTag Refl (ownerBorn (arrival episode)) (earlyApplicationFinal (opening episode))
  (freshFiber yieldingOwner Root) (freshOwnerFound (arrival episode)) (earlyApplicationChecked (opening episode)) of
    (opened ** (atOpen, parent, comp, live)) => case lifecycleRow (fst fixtureDictionaries) (snd fixtureDictionaries)
      (LAdvance 6) LFinishTag Refl (childBorn (birth episode)) (finishEnd (finish episode)) opened
      (trans acrossChild atOpen) (ownerFinished (finish episode)) of
      (finished ** (atFinish, finishParent, finishComp, finishLive)) =>
        MkLiveEndpointRow finished (trans acrossEight (trans (activeOwnerRetained (released episode))
          (cong Just (justInjective (trans (sym (ownerReached (finish episode))) atFinish)))))
          (trans finishParent parent) (trans finishComp comp) (trans finishLive live)
  where
    0 sixSeven : Not (the Nat 6 = 7)
    sixSeven Refl impossible

    0 sixEight : Not (the Nat 6 = 8)
    sixEight Refl impossible

    0 acrossChild : lookupFiber {name = Nat} {key = Bool} {world = Unit} {error = String} {value = \_ => Unit} @{fst fixtureDictionaries} 6 (registry (childBorn (birth episode))) =
      lookupFiber {name = Nat} {key = Bool} {world = Unit} {error = String} {value = \_ => Unit} @{fst fixtureDictionaries} 6 (registry (earlyApplicationFinal (opening episode)))
    acrossChild = checkedForeignRow (fst fixtureDictionaries) (snd fixtureDictionaries) 6 (OInsert 7 (ChildOf 6) (anchorComponent True))
      OInsertTag (earlyApplicationFinal (opening episode)) (childBorn (birth episode)) sixSeven (childInserted (birth episode))

    0 acrossEight : lookupFiber {name = Nat} {key = Bool} {world = Unit} {error = String} {value = \_ => Unit} @{fst fixtureDictionaries} 6 (registry (earlyApplicationFinal born)) =
      lookupFiber {name = Nat} {key = Bool} {world = Unit} {error = String} {value = \_ => Unit} @{fst fixtureDictionaries} 6 (deleteBinding @{fst fixtureDictionaries} 7 (releaseCells (released episode)))
    acrossEight = checkedForeignRow (fst fixtureDictionaries) (snd fixtureDictionaries) 6 (OInsert 8 Root (publishingRoot True)) OInsertTag
      (MkSystemState (releaseWorld (released episode)) (deleteBinding @{fst fixtureDictionaries} 7 (releaseCells (released episode))))
      (earlyApplicationFinal born) sixEight (earlyApplicationChecked born)

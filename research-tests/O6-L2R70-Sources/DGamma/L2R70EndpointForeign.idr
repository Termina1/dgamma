module DGamma.L2R70EndpointForeign

import DGamma.CP5RankedEarlyApplicabilitySpike
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.L2R10OrdinalData
import DGamma.L2R16AnchorStates
import DGamma.L2R30ReleaseRoutes
import DGamma.L2R34Native
import DGamma.L2R41ReleaseInterpreter
import DGamma.L2R53NativePublisher
import DGamma.L2R53Publisher
import DGamma.L2R53ReadySource
import DGamma.L2R65ChildBirth
import DGamma.L2R65ChildRelease
import DGamma.L2R65OwnerArrival
import DGamma.L2R65OwnerFinished
import DGamma.L2R65ReleasedEpisode
import DGamma.L2R65YieldingOwner
import DGamma.L2R66CheckedForeignRow
import DGamma.L2R66ReleaseForeignRow
import DGamma.Metatheory
import Data.DPair
import Data.Fin
import Data.List
import Decidable.Equality

%default total
%unbound_implicits off

||| Follow a foreign row from the actual publication cut through the
||| episode and its terminal Root8 Insert. Read only the chosen name.
export
0 endpointForeign : {start : SystemState Nat Bool (\_ => Unit) Unit String} ->
  {provider : Fiber Nat Bool (\_ => Unit) Unit String} -> (episode : ReleasedEpisode start provider) ->
  (born : CheckedEarlyApplication Nat Bool Unit String (\_ => Unit) (fst fixtureDictionaries) (snd fixtureDictionaries)
    (MkSystemState (releaseWorld (released episode)) (deleteBinding @{fst fixtureDictionaries} 7 (releaseCells (released episode))))
    (OInsert 8 Root (publishingRoot True)) OInsertTag) ->
  (n : Nat) -> (0 apart4 : Not (n = 4)) -> (0 apart6 : Not (n = 6)) ->
  (0 apart7 : Not (n = 7)) -> (0 apart8 : Not (n = 8)) ->
  lookupFiber {name = Nat} {key = Bool} {world = Unit} {error = String} {value = \_ => Unit} @{fst fixtureDictionaries} n (registry (earlyApplicationFinal born)) =
  lookupFiber {name = Nat} {key = Bool} {world = Unit} {error = String} {value = \_ => Unit} @{fst fixtureDictionaries} n (registry start)
endpointForeign episode born n apart4 apart6 apart7 apart8 = trans
  (checkedForeignRow (fst fixtureDictionaries) (snd fixtureDictionaries) n (OInsert 8 Root (publishingRoot True)) OInsertTag
    (MkSystemState (releaseWorld (released episode)) (deleteBinding @{fst fixtureDictionaries} 7 (releaseCells (released episode))))
    (earlyApplicationFinal born) apart8 (earlyApplicationChecked born))
  (releaseForeignRow episode n apart4 apart6 apart7)

module DGamma.L2R70EndpointSevenAbsent

import DGamma.CP3
import DGamma.CP5RankedEarlyApplicabilitySpike
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.L2R10OrdinalData
import DGamma.L2R16AnchorStates
import DGamma.L2R27Program
import DGamma.L2R30ReleaseRoutes
import DGamma.L2R34Native
import DGamma.L2R34Protocol
import DGamma.L2R36SupportAtCell
import DGamma.L2R41ReleaseInterpreter
import DGamma.L2R41ReleasePhase
import DGamma.L2R53NativePublisher
import DGamma.L2R53Publisher
import DGamma.L2R53ReadySource
import DGamma.L2R65ChildBirth
import DGamma.L2R65ChildRelease
import DGamma.L2R65OwnerArrival
import DGamma.L2R65OwnerFinished
import DGamma.L2R65PublicationForeignRow
import DGamma.L2R65ReleasedEpisode
import DGamma.L2R65YieldingOwner
import DGamma.L2R66CheckedForeignRow
import DGamma.L2R66DeclarationRoster
import DGamma.L2R66DeletedNameAbsent
import DGamma.L2R66ReleaseForeignRow
import DGamma.L2R70EndpointForeign
import DGamma.Metatheory
import Data.DPair
import Data.Fin
import Data.List
import Data.List.Elem
import Data.Maybe
import Data.Nat
import Decidable.Decidable
import Decidable.Equality
import Decidable.Equality.Core
import Prelude.Basics
import Prelude.Interfaces
import Prelude.Types

%default total
%unbound_implicits off

||| Child7's checked release leaves it absent at the terminal Root8
||| endpoint; the subsequent insertion is at a different name.
export
0 endpointSevenAbsent : {start : SystemState Nat Bool (\_ => Unit) Unit String} ->
  {provider : Fiber Nat Bool (\_ => Unit) Unit String} -> (episode : ReleasedEpisode start provider) ->
  (born : CheckedEarlyApplication Nat Bool Unit String (\_ => Unit) (fst fixtureDictionaries) (snd fixtureDictionaries)
    (MkSystemState (releaseWorld (released episode)) (deleteBinding @{fst fixtureDictionaries} 7 (releaseCells (released episode))))
    (OInsert 8 Root (publishingRoot True)) OInsertTag) ->
  (lookupFiber {name = Nat} {key = Bool} {world = Unit} {error = String} {value = \_ => Unit}
    @{fst fixtureDictionaries} 7 (registry (earlyApplicationFinal born)) = Nothing,
   isSupported @{fst fixtureDictionaries} @{snd fixtureDictionaries} 7 (earlyApplicationFinal born) = False)
endpointSevenAbsent episode born = (absent, computedSupportAtAbsent (fst fixtureDictionaries) (snd fixtureDictionaries)
  7 (earlyApplicationFinal born) absent)
  where
    0 apart : Not (the Nat 7 = 8)
    apart Refl impossible

    0 absent : lookupFiber {name = Nat} {key = Bool} {world = Unit} {error = String} {value = \_ => Unit}
      @{fst fixtureDictionaries} 7 (registry (earlyApplicationFinal born)) = Nothing
    absent = trans (checkedForeignRow (fst fixtureDictionaries) (snd fixtureDictionaries) 7 (OInsert 8 Root (publishingRoot True)) OInsertTag
      (MkSystemState (releaseWorld (released episode)) (deleteBinding @{fst fixtureDictionaries} 7 (releaseCells (released episode))))
      (earlyApplicationFinal born) apart (earlyApplicationChecked born))
      (deletedNameAbsent (fst fixtureDictionaries) 7 (releaseCells (released episode)))

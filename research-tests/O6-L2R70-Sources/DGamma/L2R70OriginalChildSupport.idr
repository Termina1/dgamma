module DGamma.L2R70OriginalChildSupport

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
import DGamma.L2R66ReleaseForeignRow
import DGamma.L2R70EndpointForeign
import DGamma.L2R70OriginalChildFrame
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

||| Child3 belongs to production support on the actual original endpoint:
||| parent0 is live and dependency-free, and Child3 is live with that parent.
export
0 originalChildSupport : (life : PublishedRootLife 5 False (publishingRootCut 2)) ->
  (episode : ReleasedEpisode (pubEnd life) (pubCell life)) ->
  (born : CheckedEarlyApplication Nat Bool Unit String (\_ => Unit) (fst fixtureDictionaries) (snd fixtureDictionaries)
    (MkSystemState (releaseWorld (released episode)) (deleteBinding @{fst fixtureDictionaries} 7 (releaseCells (released episode))))
    (OInsert 8 Root (publishingRoot True)) OInsertTag) ->
  (isSupported @{fst fixtureDictionaries} @{snd fixtureDictionaries} 0 (earlyApplicationFinal born) = True,
   isSupported @{fst fixtureDictionaries} @{snd fixtureDictionaries} 3 (earlyApplicationFinal born) = True)
originalChildSupport life episode born = case originalChildFrame life episode born of
  (found0, found3) => support (earlyApplicationFinal born) found0 found3
  where
    0 support : (end : SystemState Nat Bool (\_ => Unit) Unit String) ->
      (0 at0 : lookupFiber @{fst fixtureDictionaries} 0 (registry end) = Just (siblingFrame 3)) ->
      (0 at3 : lookupFiber @{fst fixtureDictionaries} 3 (registry end) = Just (freshFiber (siblingProgram []) (ChildOf 0))) ->
      (isSupported @{fst fixtureDictionaries} @{snd fixtureDictionaries} 0 end = True,
       isSupported @{fst fixtureDictionaries} @{snd fixtureDictionaries} 3 end = True)
    support end at0 at3 = (parent, trans (computedSupportAtCell (fst fixtureDictionaries) (snd fixtureDictionaries) 3 end
      (freshFiber (siblingProgram []) (ChildOf 0)) (ChildOf 0) at3 Refl Refl Refl) parent)
      where
        0 parent : isSupported @{fst fixtureDictionaries} @{snd fixtureDictionaries} 0 end = True
        parent = computedSupportAtCell (fst fixtureDictionaries) (snd fixtureDictionaries) 0 end (siblingFrame 3) Root at0 Refl Refl Refl

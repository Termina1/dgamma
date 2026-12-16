module DGamma.L2R70CollectOriginalRows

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
import DGamma.L2R41ReleaseInterpreter
import DGamma.L2R41ReleasePhase
import DGamma.L2R53NativePublisher
import DGamma.L2R53Publisher
import DGamma.L2R53ReadySource
import DGamma.L2R54LastRoot
import DGamma.L2R64FalseObserver
import DGamma.L2R65ChildBirth
import DGamma.L2R65ChildRelease
import DGamma.L2R65FreshProtocol
import DGamma.L2R65OwnerArrival
import DGamma.L2R65OwnerFinished
import DGamma.L2R65PublicationForeignRow
import DGamma.L2R65ReleasedEpisode
import DGamma.L2R65YieldingOwner
import DGamma.L2R66CheckedForeignRow
import DGamma.L2R66CheckedInsertRoster
import DGamma.L2R66CheckedLiveRoster
import DGamma.L2R66CheckedRemoveRoster
import DGamma.L2R66CheckedRetireRoster
import DGamma.L2R66DeclarationRoster
import DGamma.L2R66OriginalDeclarations
import DGamma.L2R66PublicationRoster
import DGamma.L2R66ReleaseForeignRow
import DGamma.L2R66ReleaseRosterRestore
import DGamma.L2R66RosterErase
import DGamma.L2R70EndpointForeign
import DGamma.L2R70LifecycleRow
import DGamma.L2R70LiveEndpointRow
import DGamma.L2R70OriginalChildFrame
import DGamma.L2R70OriginalEndpointRows
import DGamma.L2R70OriginalTerminalDeclarations
import DGamma.L2R70OwnerEndpointRow
import DGamma.L2R70PublisherEndpointRow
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
import Prelude.Types

%default total
%unbound_implicits off

||| Collect original observations at the exact reached Root8 successor.
||| The last read is the native Root8 constructor's own output evidence.
export
0 collectOriginalRows : (life : PublishedRootLife 5 False (publishingRootCut 2)) ->
  (episode : ReleasedEpisode (pubEnd life) (pubCell life)) ->
  (born : CheckedEarlyApplication Nat Bool Unit String (\_ => Unit) (fst fixtureDictionaries) (snd fixtureDictionaries)
    (MkSystemState (releaseWorld (released episode)) (deleteBinding @{fst fixtureDictionaries} 7 (releaseCells (released episode))))
    (OInsert 8 Root (publishingRoot True)) OInsertTag) ->
  (0 actual : lookupFiber {name = Nat} {key = Bool} {world = Unit} {error = String} {value = \_ => Unit}
    @{fst fixtureDictionaries} 8 (registry (earlyApplicationFinal born)) = Just (freshFiber (publishingRoot True) Root)) ->
  OriginalEndpointRows (earlyApplicationFinal born)
collectOriginalRows life episode born actual = case originalChildFrame life episode born of
  (atZero, atThree) => MkOriginalEndpointRows (originalTerminalDeclarations life episode born)
    (MkLiveEndpointRow (siblingFrame 3) atZero Refl Refl Refl)
    (MkLiveEndpointRow (freshFiber (siblingProgram []) (ChildOf 0)) atThree Refl Refl Refl)
    (publisherEndpointRow life episode born) (ownerEndpointRow episode born)
    (MkLiveEndpointRow (freshFiber (publishingRoot True) Root) actual Refl Refl Refl)

module DGamma.L2R70OriginalChildFrame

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

||| Follow both Child3 and its actual parent0 to the ORIGINAL endpoint,
||| including the final checked Root8 insertion.
export
0 originalChildFrame : (life : PublishedRootLife 5 False (publishingRootCut 2)) ->
  (episode : ReleasedEpisode (pubEnd life) (pubCell life)) ->
  (born : CheckedEarlyApplication Nat Bool Unit String (\_ => Unit) (fst fixtureDictionaries) (snd fixtureDictionaries)
    (MkSystemState (releaseWorld (released episode)) (deleteBinding @{fst fixtureDictionaries} 7 (releaseCells (released episode))))
    (OInsert 8 Root (publishingRoot True)) OInsertTag) ->
  (lookupFiber {name = Nat} {key = Bool} {world = Unit} {error = String} {value = \_ => Unit}
    @{fst fixtureDictionaries} 0 (registry (earlyApplicationFinal born)) = Just (siblingFrame 3),
   lookupFiber {name = Nat} {key = Bool} {world = Unit} {error = String} {value = \_ => Unit}
    @{fst fixtureDictionaries} 3 (registry (earlyApplicationFinal born)) = Just (freshFiber (siblingProgram []) (ChildOf 0)))
originalChildFrame life episode born =
  (trans (endpointForeign episode born 0 apart04 apart06 apart07 apart08) (trans (publicationForeignRow life 0 apart05) Refl),
   trans (endpointForeign episode born 3 apart34 apart36 apart37 apart38) (trans (publicationForeignRow life 3 apart35) Refl))
  where
    0 apart04 : Not (the Nat 0 = 4)
    apart04 Refl impossible

    0 apart05 : Not (the Nat 0 = 5)
    apart05 Refl impossible

    0 apart06 : Not (the Nat 0 = 6)
    apart06 Refl impossible

    0 apart07 : Not (the Nat 0 = 7)
    apart07 Refl impossible

    0 apart08 : Not (the Nat 0 = 8)
    apart08 Refl impossible

    0 apart34 : Not (the Nat 3 = 4)
    apart34 Refl impossible

    0 apart35 : Not (the Nat 3 = 5)
    apart35 Refl impossible

    0 apart36 : Not (the Nat 3 = 6)
    apart36 Refl impossible

    0 apart37 : Not (the Nat 3 = 7)
    apart37 Refl impossible

    0 apart38 : Not (the Nat 3 = 8)
    apart38 Refl impossible

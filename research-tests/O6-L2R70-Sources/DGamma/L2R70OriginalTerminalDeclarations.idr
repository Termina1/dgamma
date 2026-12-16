module DGamma.L2R70OriginalTerminalDeclarations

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

||| Exhaust the original endpoint's physical names from actual native
||| edits. Only the name/provisions projection is compared to a literal.
export
0 originalTerminalDeclarations : (life : PublishedRootLife 5 False (publishingRootCut 2)) ->
  (episode : ReleasedEpisode (pubEnd life) (pubCell life)) ->
  (born : CheckedEarlyApplication Nat Bool Unit String (\_ => Unit) (fst fixtureDictionaries) (snd fixtureDictionaries)
    (MkSystemState (releaseWorld (released episode)) (deleteBinding @{fst fixtureDictionaries} 7 (releaseCells (released episode))))
    (OInsert 8 Root (publishingRoot True)) OInsertTag) ->
  declarationRoster {name = Nat} {key = Bool} {world = Unit} {error = String} {value = \_ => Unit}
    (bindings (registry (earlyApplicationFinal born))) = [(8,[True]), (6,[]), (5,[False]), (3,[]), (0,[])]
originalTerminalDeclarations life episode born =
  case lifecycleRow (fst fixtureDictionaries) (snd fixtureDictionaries) (LBegin 6) LBeginTag Refl
    (ownerBorn (arrival episode)) (earlyApplicationFinal (opening episode)) (freshFiber yieldingOwner Root)
    (freshOwnerFound (arrival episode)) (earlyApplicationChecked (opening episode)) of
    (opened ** (atOpen, _, _, _)) => trans eightInserted (cong ((8,[True]) ::)
      (trans (releaseRosterRestore episode) (trans
        (checkedLiveRoster (fst fixtureDictionaries) (snd fixtureDictionaries) (LBegin 6) LBeginTag
          (ownerBorn (arrival episode)) (earlyApplicationFinal (opening episode)) (earlyApplicationChecked (opening episode))
          (freshFiber yieldingOwner Root) opened (freshOwnerFound (arrival episode)) atOpen)
        (trans sixInserted (cong ((6,[]) ::) cleared)))))
  where
    St : Type
    St = SystemState Nat Bool (\_ => Unit) Unit String

    roster : St -> List (Nat, List Bool)
    roster cut = declarationRoster {name = Nat} {key = Bool} {world = Unit} {error = String} {value = \_ => Unit}
      (bindings (registry cut))

    0 cleared : roster (afterOldRemove (arrival episode)) = [(5,[False]), (3,[]), (0,[])]
    cleared = trans (checkedRemoveRoster (fst fixtureDictionaries) (snd fixtureDictionaries) 4
      (afterOldRetire (arrival episode)) (afterOldRemove (arrival episode)) (oldRemoved (arrival episode)))
      (trans (cong (rosterErase (fst fixtureDictionaries) 4)
        (trans (checkedRetireRoster (fst fixtureDictionaries) (snd fixtureDictionaries) 4
          (pubEnd life) (afterOldRetire (arrival episode)) (oldRetired (arrival episode)))
          (trans (publicationRoster life) originalDeclarations))) Refl)

    0 sixInserted : roster (ownerBorn (arrival episode)) = (6,[]) :: roster (afterOldRemove (arrival episode))
    sixInserted = checkedInsertRoster (fst fixtureDictionaries) (snd fixtureDictionaries) 6 Root yieldingOwner
      (afterOldRemove (arrival episode)) (ownerBorn (arrival episode)) (ownerInserted (arrival episode))

    0 afterRelease : St
    afterRelease = MkSystemState (releaseWorld (released episode)) (deleteBinding @{fst fixtureDictionaries} 7 (releaseCells (released episode)))

    0 eightInserted : roster (earlyApplicationFinal born) = (8,[True]) :: roster afterRelease
    eightInserted = checkedInsertRoster (fst fixtureDictionaries) (snd fixtureDictionaries) 8 Root (publishingRoot True)
      afterRelease (earlyApplicationFinal born) (earlyApplicationChecked born)

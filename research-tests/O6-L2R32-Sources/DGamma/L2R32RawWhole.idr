module DGamma.L2R32RawWhole

import Builtin
import Prelude.Basics
import Prelude.Types
import Prelude.EqOrd
import Prelude.Interfaces
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP3
import DGamma.CP4RuntimeBindings
import DGamma.CP5ActorLifecycleOnlyExtended
import DGamma.L2R2SmallStates
import DGamma.L2R10OrdinalData
import DGamma.L2R16AnchorStates
import DGamma.L2R18HistoryCut
import DGamma.L2R18ReleaseInterval
import DGamma.L2R21Episode
import DGamma.L2R23ChainWord
import DGamma.L2R27Native
import DGamma.L2R27Program
import DGamma.L2R28InternalSchedules
import DGamma.L2R29LinkedSiblingRun
import DGamma.L2R30LeafFrames
import DGamma.L2R30ReleaseRoutes
import DGamma.L2R30ThreeReleased
import DGamma.L2R30RoutedReleaseEpisode
import DGamma.L2R31QuietPrefix
import DGamma.L2R32ReleasePhaseFrame
import DGamma.L2R32QuietReachedCapital
import DGamma.L2R32RosterStem
import Data.Bool
import Data.DPair
import Data.Fin
import Data.List
import Data.List.Elem
import Data.List.Quantifiers
import Data.Maybe
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| Native-only extension of the real common stem by the R30 raw extra
||| child and Retire. The grammar uses its exact ChildOf label and lookup;
||| this is NOT proof of a third protocol yield.
public export
0 rawThreeRosterStem : OpenBeforeSiblingReleases Nat Bool Unit String (\k => Unit)
  (fst fixtureDictionaries) (snd fixtureDictionaries) 0 (registeredState 0) (tripleCut 2)
rawThreeRosterStem = MkOpenBeforeSiblingReleases (priorState licensedRosterStem) (openedState licensedRosterStem)
  (priorNative licensedRosterStem) (openedNative licensedRosterStem) (appendTransitions (ownerBody licensedRosterStem) tripleBootstrap)
  (noEarlierOwnerLifecycle licensedRosterStem)
  (appendOwnedReleaseTrace tripleBootstrap (ownerBodyGrammar licensedRosterStem) addedOwned)
  (keepLifeBeforeReleaseSuffix tripleBootstrap (ownerEarlierLife licensedRosterStem))
  (appendInstalledTrace (ownerBody licensedRosterStem) tripleBootstrap (ownerInstalled licensedRosterStem) addedInstalled)
  where
    0 childBirth : Transition (tripleCut 0) (tripleCut 1)
    childBirth = Fired (fst fixtureDictionaries) (snd fixtureDictionaries) (OInsert 3 (ChildOf 0) (smallComponent False)) OInsertTag Refl
    0 childRetire : Transition (tripleCut 1) (tripleCut 2)
    childRetire = Fired (fst fixtureDictionaries) (snd fixtureDictionaries) (ORetire 3) ORetireTag Refl
    0 addedOwned : ActorLifecycleOnlyExtended (fst fixtureDictionaries) 0 tripleBootstrap
    addedOwned = ExtendedYieldedRegistrationStep childBirth (MoreTransitions childRetire NoTransitions) Refl
      (ExtendedChildRetireStep childRetire NoTransitions 3 (freshFiber (smallComponent False) (ChildOf 0)) Refl Refl Refl ExtendedLifecycleEnd)
    0 addedInstalled : InstalledTrace Nat Bool Unit String (\k => Unit) (fst fixtureDictionaries) (snd fixtureDictionaries) 0 tripleBootstrap
    addedInstalled = InstalledStep (OInsert 3 (ChildOf 0) (smallComponent False)) OInsertTag Refl (MoreTransitions childRetire NoTransitions) Refl
      (InstalledStep (ORetire 3) ORetireTag Refl NoTransitions Refl (InstalledEnd Refl))

||| Scan before the three native sibling removals, not before the last one.
export
0 rawBeforeRosterQuiet : All (\a => nonRemoveLabel a = True) (chainWord (appendTransitions prefixThroughSiblingRetirements tripleBootstrap))
rawBeforeRosterQuiet = Refl :: Refl :: Refl :: Refl :: Refl :: Refl :: Refl :: Refl :: Refl :: Refl :: []

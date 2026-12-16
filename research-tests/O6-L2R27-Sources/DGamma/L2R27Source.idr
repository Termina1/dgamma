module DGamma.L2R27Source

import Builtin
import Prelude.Basics
import Prelude.EqOrd
import Prelude.Interfaces
import Prelude.Types
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP3
import DGamma.L2R27Program
import DGamma.L2R27Native
import DGamma.L2R26RawValidity
import DGamma.CP4RuntimeBindings
import DGamma.Effects
import DGamma.L2R7Classifier
import DGamma.L2R24CompactFront
import DGamma.L2R26WordBirth
import DGamma.CP5AvailabilityAwarePlacement
import DGamma.CP5UniqueRawNameInsertions
import DGamma.L2R2SmallStates
import DGamma.L2R3ForcedClosure
import DGamma.L2R5RootCatalog
import DGamma.L2R6Anchors
import DGamma.L2R6ForcedScan
import DGamma.L2R6FrontNormal
import DGamma.L2R6Iteration
import DGamma.L2R6Phase
import DGamma.L2R10OrdinalData
import DGamma.L2R11WordInventory
import DGamma.L2R16AnchorStates
import DGamma.L2R16AnchorTrace
import DGamma.L2R16AnchorNative
import DGamma.L2R16AnchorTrail
import DGamma.L2R19PrefixFixtures
import DGamma.L2R22SelectedObservations
import DGamma.L2R23SelectedPhase
import DGamma.L2R8NativeWords
import DGamma.L2R13TerminalMove
import DGamma.L2R16AnchorSegments
import DGamma.L2R18AnchorPassage
import DGamma.L2R18NativePassage
import DGamma.L2R11ClassifierSquare
import DGamma.L2R16AnchorSquare
import DGamma.L2R16ProductionBridge
import Prelude.Num
import Decidable.Equality.Core
import DGamma.L2R19PrefixPhases
import DGamma.L2R10PhaseScan
import DGamma.L2R9OrdinalScan
import Data.Fin
import Data.List.Quantifiers
import Data.Bool
import Data.DPair
import Data.List
import Data.List.Elem
import Data.Maybe
import Data.Nat
import Decidable.Decidable
import Decidable.Equality

%default total
%unbound_implicits off

||| Valid literal empty origin, with the checking monitor satisfied at
||| every target of the *same* constructor-assembled native run.
export
0 registeredValidity :
  (bindings (registry (registeredState 0)) = [],
   registryWellFormed @{fst fixtureDictionaries} @{snd fixtureDictionaries} (registeredState 0) = True,
   MonitorTargets registeredRun)
registeredValidity = (Refl, Refl, monitorEveryNativeTarget registeredRun)

||| Whole availability built from the disciplined native chain, not a replay.
public export
0 registeredTrail : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace Nat Bool Unit String (\key => Unit) registeredRun
registeredTrail = nativeTrailOfChain registeredRun

||| Both old front/no-forced-control bits on the actual registered source.
export
0 registeredSourceBits : scanFrontDisposition (fst fixtureDictionaries) (snd fixtureDictionaries) registeredTrail 0 False registeredTrail = (True, True)
registeredSourceBits = Refl

||| Direct phase side tests across all twelve source edges, including
||| actual LIter and LFinish in the same actor-owned release history.
export
0 registeredPhaseAdmission : prefixPhasesCheck (fst fixtureDictionaries) (snd fixtureDictionaries) registeredTrail registeredTrail = True
registeredPhaseAdmission = Refl

||| Construct every genuinely forced source phase from actual native cuts.
export
0 registeredPhases : (entry : RootCatalogEntry Nat Bool Unit String (\key => Unit)) ->
  (0 member : Elem entry (scanRootCatalog 0 registeredTrail)) ->
  (0 forced : ForcedOnTrace (fst fixtureDictionaries) (snd fixtureDictionaries) registeredTrail (catalogOrdinal entry)) ->
  ForcedRootPhase Nat Bool Unit String (\key => Unit) (fst fixtureDictionaries) (snd fixtureDictionaries) registeredTrail entry
registeredPhases = prefixTestsProduceForcedFamily (fst fixtureDictionaries) (snd fixtureDictionaries) registeredTrail registeredTrail
  NoTransitions Refl registeredPhaseAdmission

||| Root4 is key-forced at physical 10, with distance 2 on the whole catalog.
export
0 registeredSelected :
  (Elem (MkRootCatalogEntry 10 4 (anchorComponent True)) (scanRootCatalog 0 registeredTrail),
   ForcedOnTrace (fst fixtureDictionaries) (snd fixtureDictionaries) registeredTrail 10,
   rootDistance (fst fixtureDictionaries) (snd fixtureDictionaries) registeredTrail 10 = 2)
registeredSelected = (There Here, KeyForces {ordinal = 10} (There Here) Refl, Refl)

||| The only earlier catalog item is the parent, with old distance zero.
export
0 registeredEarlierPlaced : (entry : RootCatalogEntry Nat Bool Unit String (\key => Unit)) ->
  (0 member : Elem entry (scanRootCatalog 0 registeredTrail)) -> (0 earlier : LT (catalogOrdinal entry) 10) ->
  (0 forced : ForcedOnTrace (fst fixtureDictionaries) (snd fixtureDictionaries) registeredTrail (catalogOrdinal entry)) ->
  rootDistance (fst fixtureDictionaries) (snd fixtureDictionaries) registeredTrail (catalogOrdinal entry) = 0
registeredEarlierPlaced _ Here earlier forced = Refl
registeredEarlierPlaced _ (There Here) earlier forced = absurd (succNotLTEpred earlier)
registeredEarlierPlaced _ (There (There Here)) earlier forced = absurd (succNotLTEpred (lteSuccLeft earlier))
registeredEarlierPlaced _ (There (There (There later))) earlier forced = absurd later

||| Root0 is not in the least forced closure.
export
0 registeredRoot0Unforced : Not (ForcedOnTrace (fst fixtureDictionaries) (snd fixtureDictionaries) registeredTrail 0)
registeredRoot0Unforced forced = absurd (classifyForcedComplete (fst fixtureDictionaries) (snd fixtureDictionaries) registeredTrail
  (MkRootCatalogEntry 0 0 registeredParent) False Refl forced)

module DGamma.L2R45Roots

import Builtin
import Prelude.Basics
import Prelude.Interfaces
import Prelude.Types
import Data.Bool
import Data.Nat
import Data.Fin
import Data.DPair
import Data.List
import Data.List.Elem
import Data.List.Quantifiers
import Data.Maybe
import Decidable.Equality
import Decidable.Decidable
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP3
import DGamma.CP4RuntimeBindings
import DGamma.L2R10OrdinalData
import DGamma.L2R16AnchorStates
import DGamma.L2R27Program
import DGamma.L2R34Protocol
import DGamma.L2R34Native
import DGamma.L2R34Release
import DGamma.L2R23ChainWord
import DGamma.L2R30LeafFrames
import DGamma.L2R30ReleaseRoutes
import DGamma.L2R30RoutedReleaseEpisode
import DGamma.L2R31QuietPrefix
import DGamma.L2R32QuietReachedCapital
import DGamma.L2R41ReleaseScript
import DGamma.L2R41ReleaseInterpreter
import DGamma.L2R41ReleasePhase
import DGamma.L2R42Distinct
import DGamma.L2R42NormalWord
import DGamma.L2R42Anchor
import DGamma.L2R42Normalize
import DGamma.L2R42NormalLaws
import DGamma.L2R44Priority
import DGamma.L2R44SourceChoice
import DGamma.L2R44CanonicalRun
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.L2R35LeafSuffix
import DGamma.L2R35HistoryBox
import DGamma.L2R35ObservedOpening
import DGamma.L2R36PlacedPair
import DGamma.L2R36SiblingCells
import DGamma.L2R37LeafValid
import DGamma.L2R38ExactAppend
import DGamma.L2R38ReturnedRoot4At
import DGamma.L2R38Root5Stages
import DGamma.L2R38Root45Append
import DGamma.L2R38SharedHistory
import DGamma.L2R38IntegrateRoot45
import DGamma.L2R38FinalEndpoint
import DGamma.L2R38Root45Cells
import DGamma.L2R38PairedRoot45Cells
import DGamma.L2R41Root45Endpoint
import DGamma.L2R41Root45Health
import DGamma.L2R45Source
import DGamma.L2R45Call
import DGamma.L2R45Survivor
import DGamma.L2R45Placement
import DGamma.L2R33ReachedRegistration
import DGamma.L2R41EndpointBridge
import DGamma.L2R45CallFacts
import DGamma.CP5RankedEarlyApplicabilitySpike
import DGamma.L2R37Root4
import DGamma.L2R38Root4Frame
import DGamma.L2R39ParentStem

%default total
%unbound_implicits off

||| Advance the existing Root4 at the actual canonical Child3 Finish.
||| This checked singleton life obtains its own end from the real checks.
public export
0 canonicalRoot4Life : (end : SystemState Nat Bool (\key => Unit) Unit String **
  EmptyLeafLife (fst fixtureDictionaries) (snd fixtureDictionaries) [4]
    (earlyApplicationFinal canonicalNeutralFinish) end)
canonicalRoot4Life = DGamma.L2R37Root4.startSupportedRoot4 (earlyApplicationFinal canonicalNeutralFinish) canonicalFinishedCells
  (singletonLeafValid (fst fixtureDictionaries) (snd fixtureDictionaries) canonicalNeutralLife)

||| The actual Root4 Begin/Finish changes only its own active cell. Child3
||| and the already inserted Root5 stay available for the next checks.
export
0 canonicalRoot4Frame : Root4Frame (earlyApplicationFinal canonicalNeutralFinish) (DPair.fst canonicalRoot4Life)
canonicalRoot4Frame = observeRoot4Life canonicalFinishedCells (DPair.snd canonicalRoot4Life)

||| Check Root5 on the exact new Root4 closing cut, not on the old BA
||| endpoint and not on a separately chosen well-formed state.
public export
0 canonicalRoot5Life : (end : SystemState Nat Bool (\key => Unit) Unit String **
  EmptyLeafLife (fst fixtureDictionaries) (snd fixtureDictionaries) [5] (DPair.fst canonicalRoot4Life) end)
canonicalRoot5Life = startRoot5FromFrame (DPair.fst canonicalRoot4Life) canonicalRoot4Frame

||| Observe each active surviving cell at this actual Root5 Finish,
||| including Child3@parent0 and both newly finished roots.
export
0 canonicalRoot45Cells : Root45Cells (DPair.fst canonicalRoot5Life)
canonicalRoot45Cells = observeRoot5Life canonicalRoot4Frame (DPair.snd canonicalRoot5Life)

||| Quiet and nonfailed range over every binding of the actual final
||| registry after Child3, Root4, then Root5 finish.
export
0 canonicalRoot45Health :
  (quiet @{fst fixtureDictionaries} @{snd fixtureDictionaries} (DPair.fst canonicalRoot5Life) = True,
   noFailedFibers (DPair.fst canonicalRoot5Life) = True)
canonicalRoot45Health = root45RegistryChecks (DPair.fst canonicalRoot5Life) canonicalRoot45Cells

||| The single right trajectory is the canonical child tape followed by
||| precisely the two computed native singleton life spines.
public export
0 canonicalRootsTape : Transitions (siblingState 0) (DPair.fst canonicalRoot5Life)
canonicalRootsTape = appendTransitions (appendTransitions canonicalChildTape
  (leafLifeTrace (fst fixtureDictionaries) (snd fixtureDictionaries) (DPair.snd canonicalRoot4Life)))
  (leafLifeTrace (fst fixtureDictionaries) (snd fixtureDictionaries) (DPair.snd canonicalRoot5Life))

||| The actual canonical Child3 path and its Root4/Root5 extension
||| share the same literal generation prefix. The added lives cannot
||| create child births; historical removals still are not withdrawals.
export
0 canonicalRootsHistory : CanonicalRegistrationCorrespondence canonicalChildTape canonicalRootsTape []
canonicalRootsHistory = generationHistoryFromFrames siblingPrefix sharedChild
  (appendNoChildFrameLife (appendNoChildFrameLife sharedChild (DPair.snd canonicalRoot4Life)) (DPair.snd canonicalRoot5Life))
  where
    0 sharedChild : SharedNoChildFrame siblingPrefix canonicalChildTape
    sharedChild = appendNoChildFrameLife
      (MkSharedNoChildFrame (releaseRouteTrace siblingBARoute) Refl (releaseRouteChildFree siblingBARoute)) canonicalNeutralLife

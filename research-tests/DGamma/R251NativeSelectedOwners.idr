module DGamma.R251NativeSelectedOwners

import DGamma.CP3
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5O19OperationalAssemblySpike
import DGamma.CP5O19OriginalBlockClassSpike
import DGamma.CP5O19SurfaceSpike
import DGamma.CP5RankedEarlyApplicabilitySpike
import DGamma.CP5UniqueRawNameInsertions
import DGamma.Calculus
import DGamma.CalculusChecks
import DGamma.Coeffects
import DGamma.Core
import DGamma.Metatheory
import DGamma.R221BABlockShape
import DGamma.R224LegacySyntax
import DGamma.R247InspectOutsideLifecycle
import DGamma.R247SupportWordDecision
import DGamma.R248CheckLegacyBlocks
import DGamma.R248CheckNoGeneratedChild
import DGamma.R248CheckSwapSafety
import DGamma.R248FindAdjacentOrderSwap
import DGamma.R248SelectLegacyAdjacent
import DGamma.R248SwapOrderWitness
import DGamma.R250CommonPrefix
import DGamma.R250MovedSuffix
import DGamma.R250NativeCuts
import DGamma.R250NativeEdges
import DGamma.R250PairedTape
import DGamma.R250RightFirstCuts
import DGamma.R251AfterChild
import DGamma.R251AfterParent
import DGamma.R251AllSerialGaps
import DGamma.R251BeforeMembers
import DGamma.R251BlockBeforeFromGap
import DGamma.R251ChildEpisode
import DGamma.R251ComposeSerialGap
import DGamma.R251CursorGap
import DGamma.R251EmptySerialGap
import DGamma.R251FinishEpisode
import DGamma.R251FirstMovedEpisode
import DGamma.R251LastMovedEpisode
import DGamma.R251LastRootLeading
import DGamma.R251LastRootTrace
import DGamma.R251MovedTiling
import DGamma.R251NativeAfterParent
import DGamma.R251NativeAfterRoots
import DGamma.R251NativeBlocks
import DGamma.R251NativeCoverage
import DGamma.R251NativeLegacySelection
import DGamma.R251NativeRosterUnique
import DGamma.R251NativeStitchExact
import DGamma.R251NativeTiling
import DGamma.R251ParentEpisode
import DGamma.R251RangesFromGap
import DGamma.R251ReadJust
import DGamma.R251ReadYes
import DGamma.R251RootLeading
import DGamma.R251SerialDecomposition
import DGamma.R251SerialEpisode
import DGamma.R251SerialGap
import DGamma.R251SerialJoin
import DGamma.R251SerialTiling
import DGamma.R251SerialWindow
import DGamma.R251SharedExteriors
import DGamma.R45BareDiamondDisciplineCounterexamplePositive
import Data.Fin
import Data.List
import Data.List.Elem
import Data.Maybe
import Data.Nat
import Decidable.Decidable
import Decidable.Equality

%default total
%unbound_implicits off

||| Observe the actual selected source order transposition: shared actors
||| 0 and 3 remain in front; the selected adjacent pair is 1 then 2.
public export
0 r251NativeSelectedOwners :
  (premises : ReplayInvariantBundle Nat R45Key Unit String R45Value r45Protocol r45NameEq r45KeyEq (r250PairedTape False)) ->
  (unique : UniqueRawNameInsertions Nat R45Key Unit String R45Value r45NameEq r45KeyEq (r250PairedTape False)) ->
  map (\(swap ** _) => (actorPrefix swap, actorLeft swap, actorRight swap))
    (r251NativeLegacySelection premises unique) = Just (the (List Nat, Nat, Nat) ([0,3], 1, 2))
r251NativeSelectedOwners premises unique = Refl

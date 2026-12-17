module DGamma.L2R22TripleMeasured

import Builtin
import Prelude.Types
import Prelude.Basics
import Prelude.Interfaces
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP3
import DGamma.CP4RuntimeBindings
import DGamma.L2R5CurrentCut
import DGamma.CP5AvailabilityAwarePlacement
import DGamma.L2R2SmallStates
import DGamma.L2R8NativeWords
import DGamma.L2R13TerminalMove
import DGamma.L2R16AnchorSegments
import DGamma.L2R16AnchorNative
import DGamma.L2R16AnchorStates
import DGamma.L2R16AnchorTrace
import DGamma.L2R16AnchorTrail
import DGamma.L2R18NativePassage
import DGamma.L2R19IndexedCore
import DGamma.L2R19Root5Passage
import Data.DPair
import Data.Maybe
import Data.Nat
import Decidable.Equality

import DGamma.L2R10OrdinalData
import DGamma.L2R10PhaseScan
import DGamma.L2R11ClassifierSquare
import DGamma.L2R13NativeSuffixFrames
import DGamma.L2R16AnchorSquare
import DGamma.L2R16ProductionBridge
import DGamma.L2R17ExternalWord
import DGamma.L2R17LexMeasure
import DGamma.L2R17LexFixture
import DGamma.L2R17LexNative
import DGamma.L2R17PhaseInterval
import DGamma.L2R18AnchorPassage
import DGamma.L2R18PhaseLexMove
import DGamma.L2R19Hoisted
import DGamma.L2R19PrefixPhases
import DGamma.L2R3ForcedClosure
import DGamma.L2R5Extensional
import DGamma.L2R5RootCatalog
import DGamma.L2R6Anchors
import DGamma.L2R6ForcedScan
import DGamma.L2R6Iteration
import DGamma.L2R6Phase
import DGamma.L2R7CatalogBirth
import DGamma.L2R9OrdinalScan
import Data.Bool
import Data.Fin
import Data.List
import Data.List.Elem
import Data.List.Quantifiers
import Data.Vect
import Decidable.Decidable
import Decidable.Equality.Core
import Prelude.EqOrd
import Prelude.Num

import DGamma.L2R19PhaseStructure
import DGamma.L2R20Frontier

import DGamma.L2R20ReleaseBarrier

import DGamma.L2R20RetireSquare
import DGamma.L2R20RetireSpine
import DGamma.L2R20RetireScans
import DGamma.L2R20RetireNormalize

import DGamma.CP5ActorLifecycleOnlyExtended
import DGamma.L2R3Attached
import DGamma.L2R3AttachedGap
import DGamma.L2R18HistoryCut
import DGamma.L2R20RetireFixture
import DGamma.L2R21Episode
import DGamma.L2R21Grammar
import DGamma.L2R21Terminal

import DGamma.L2R21Group
import DGamma.L2R21GroupTerminal
import DGamma.L2R22ArbitraryGroup
import DGamma.L2R22TripleFixture
import DGamma.L2R22TripleEpisode
import DGamma.L2R22TripleCases
import DGamma.L2R22SelectedObservations

%default total
%unbound_implicits off

||| Exact native birth identities, order, and physical slots before and
||| after the checked compacted alternative. The two gaps are genuine.
public export
0 triCatalogs :
  (scanRootCatalog 0 (orderedWholeTrail {nameEq = fst triDictionaries} {keyEq = snd triDictionaries} {seed = 4}
    {firstComp = triLeaf (Just 0)} triBase (gRoot4 triChecks) (observeGroupTail (snd triDelayedTail))) =
      [MkRootCatalogEntry 5 4 (triLeaf (Just 0)), MkRootCatalogEntry 7 5 (triLeaf (Just 1)), MkRootCatalogEntry 9 7 (triLeaf (Just 2))],
   scanRootCatalog 0 (orderedWholeTrail {nameEq = fst triDictionaries} {keyEq = snd triDictionaries} {seed = 4}
    {firstComp = triLeaf (Just 0)} triBase (gRoot4 triChecks) (snd triCompactTail)) =
      [MkRootCatalogEntry 5 4 (triLeaf (Just 0)), MkRootCatalogEntry 6 5 (triLeaf (Just 1)), MkRootCatalogEntry 7 7 (triLeaf (Just 2))])
triCatalogs = (trans (catalogFromExactChain 0
  (orderedWholeTrail {nameEq = fst triDictionaries} {keyEq = snd triDictionaries} {seed = 4}
    {firstComp = triLeaf (Just 0)} triBase (gRoot4 triChecks) (observeGroupTail (snd triDelayedTail)))) Refl,
  trans (catalogFromExactChain 0
  (orderedWholeTrail {nameEq = fst triDictionaries} {keyEq = snd triDictionaries} {seed = 4}
    {firstComp = triLeaf (Just 0)} triBase (gRoot4 triChecks) (snd triCompactTail))) Refl)

||| Nonvacuous third-root phases on both actual schedules, from the one
||| authentic original release (the third component has no own release).
public export
0 triThirdPhases :
  (ForcedRootPhase Nat Nat Unit String (\key => Unit) (fst triDictionaries) (snd triDictionaries)
    (orderedWholeTrail {nameEq = fst triDictionaries} {keyEq = snd triDictionaries} {seed = 4}
      {firstComp = triLeaf (Just 0)} triBase (gRoot4 triChecks) (observeGroupTail (snd triDelayedTail)))
      (MkRootCatalogEntry 9 7 (triLeaf (Just 2))),
   ForcedRootPhase Nat Nat Unit String (\key => Unit) (fst triDictionaries) (snd triDictionaries)
    (orderedWholeTrail {nameEq = fst triDictionaries} {keyEq = snd triDictionaries} {seed = 4}
      {firstComp = triLeaf (Just 0)} triBase (gRoot4 triChecks) (snd triCompactTail))
      (MkRootCatalogEntry 7 7 (triLeaf (Just 2))))
triThirdPhases =
  (snd (arbitraryGroupPhases triBase triReady (gRoot4 triChecks) (observeGroupTail (snd triDelayedTail))
    (MkRootCatalogEntry 9 7 (triLeaf (Just 2)))
    (replace {p = Elem (MkRootCatalogEntry 9 7 (triLeaf (Just 2)))} (sym (fst triCatalogs)) (There (There Here)))),
   snd (arbitraryGroupPhases triBase triReady (gRoot4 triChecks) (snd triCompactTail)
    (MkRootCatalogEntry 7 7 (triLeaf (Just 2)))
    (replace {p = Elem (MkRootCatalogEntry 7 7 (triLeaf (Just 2)))} (sym (snd triCatalogs)) (There (There Here)))))

||| The two concrete native endpoints agree on the runtime bindings and the
||| world; this does not assert equality of registry proof fields.
public export
0 triEndpointAgreement : RegistryExtensional Nat Nat Unit String (\key => Unit) (fst triDictionaries) (triState 10) (triState 14)
triEndpointAgreement = snapshotIntoExtensional (fst triDictionaries) (triState 10) (triState 14) Refl

||| Genuine three-member native production bundle. The second is justified
||| by the first's local membership and the third specifically by the SECOND
||| member already in this same bundle's history. Earlier than the first is
||| empty, and history is never supplied by another bundle.
public export
0 triOrderedProductionBundle : DGamma.CP3.OrderedForcedRootBundle (fst triDictionaries) 0 (releaseCore triReleaseEpisode) []
  (MoreTransitions (Fired {before = triState 5} {afterState = triState 6} (fst triDictionaries) (snd triDictionaries) (OInsert 4 Root (triLeaf (Just 0))) OInsertTag (gRoot4 triChecks))
    (MoreTransitions (Fired {before = triState 6} {afterState = triState 11} (fst triDictionaries) (snd triDictionaries) (OInsert 5 Root (triLeaf (Just 1))) OInsertTag (gEarly5 triChecks))
      (MoreTransitions (Fired {before = triState 11} {afterState = triState 12} (fst triDictionaries) (snd triDictionaries) (OInsert 7 Root (triLeaf (Just 2))) OInsertTag (gEarly7 triChecks)) NoTransitions)))
triOrderedProductionBundle =
  DGamma.CP3.ForcedBundleInsert 4 (triLeaf (Just 0)) firstEdge _ Refl
    (DGamma.CP3.KeyReleased (productionRelease (episodeLocalRelease triReleaseEpisode)))
    (DGamma.CP3.ForcedBundleInsert 5 (triLeaf (Just 1)) secondEdge _ Refl (DGamma.CP3.EarlierForcedRoot {earlier = 4} Here)
      (DGamma.CP3.ForcedBundleInsert 7 (triLeaf (Just 2)) thirdEdge NoTransitions Refl
        (DGamma.CP3.EarlierForcedRoot {earlier = 5} Here) DGamma.CP3.ForcedBundleEnd))
  where
    0 firstEdge : Transition (triState 5) (triState 6)
    firstEdge = Fired {before = triState 5} {afterState = triState 6} (fst triDictionaries) (snd triDictionaries) (OInsert 4 Root (triLeaf (Just 0))) OInsertTag (gRoot4 triChecks)
    0 secondEdge : Transition (triState 6) (triState 11)
    secondEdge = Fired {before = triState 6} {afterState = triState 11} (fst triDictionaries) (snd triDictionaries) (OInsert 5 Root (triLeaf (Just 1))) OInsertTag (gEarly5 triChecks)
    0 thirdEdge : Transition (triState 11) (triState 12)
    thirdEdge = Fired {before = triState 11} {afterState = triState 12} (fst triDictionaries) (snd triDictionaries) (OInsert 7 Root (triLeaf (Just 2))) OInsertTag (gEarly7 triChecks)

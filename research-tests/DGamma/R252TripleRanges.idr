module DGamma.R252TripleRanges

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
import DGamma.R250NativeCuts
import DGamma.R250NativeEdges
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
import DGamma.R252ThirdRootGap
import DGamma.R252TripleAfterRoots
import DGamma.R252TripleBlocks
import DGamma.R252TripleCoverage
import DGamma.R252TripleCut
import DGamma.R252TripleEpisodes
import DGamma.R252TripleRosterUnique
import DGamma.R252TripleTails
import DGamma.R252TripleTape
import DGamma.R252TripleTiling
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

||| Absolute openings and full opening-plus-body lengths read from the
||| actual source decomposition. The Child3 gap contains Root4's birth.
public export
0 r252TripleRanges :
  (map (\pair => (transitionCount (traceBeforeBlock (decomposedBlock r252TripleBlocks (fst pair) (snd pair))),
                 S (transitionCount (blockBody (decomposedBlock r252TripleBlocks (fst pair) (snd pair))))))
    (the (List (owner : Nat ** Elem owner [0,3,1,2,4]))
      [(0 ** Here), (3 ** There Here), (1 ** There (There Here)),
       (2 ** There (There (There Here))), (4 ** There (There (There (There Here))))])) =
  [(3,3),(6,2),(9,2),(11,2),(13,2)]
r252TripleRanges = Refl

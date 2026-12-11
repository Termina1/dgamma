module DGamma.L2R45Placement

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
import DGamma.CP5RankedEarlyApplicabilitySpike
import DGamma.L2R39ParentStem
import DGamma.L2R35LeafSuffix
import DGamma.L2R35ObservedOpening
import DGamma.L2R35OriginalNeutralPair
import DGamma.L2R35HistoryBox
import DGamma.L2R36HistorySplice
import DGamma.L2R36SiblingCells
import DGamma.L2R36SupportOrder
import DGamma.L2R36ReachedCells
import DGamma.L2R36InputCursor
import DGamma.L2R36Placement
import DGamma.L2R36PlacedPair
import DGamma.L2R37LeafValid
import DGamma.L2R38SharedHistory
import DGamma.L2R45Source
import DGamma.L2R45Call
import DGamma.L2R45Survivor
import DGamma.L2R45CallFacts

%default total
%unbound_implicits off

||| The actual canonical Child3 Finish has its own checked support
||| linearization, not a copied order certificate from the old BA run.
export
0 reachedChildSupportOrder : LinearizesSupport Nat Bool Unit String (\key => Unit)
  (fst fixtureDictionaries) (snd fixtureDictionaries) (earlyApplicationFinal canonicalNeutralFinish) [0,3,4,5]
reachedChildSupportOrder = finishedSiblingLinearizes (earlyApplicationFinal canonicalNeutralFinish) canonicalFinishedCells

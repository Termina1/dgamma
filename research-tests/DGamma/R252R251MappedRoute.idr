module DGamma.R252R251MappedRoute

import DGamma.CP3
import DGamma.CP5ConfluenceCanonicalSortSpike
import DGamma.CP5ConfluenceDeletionChainSpike
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5ConfluenceRenamingCompositionSpike
import DGamma.CP5GeneratedOrchestrationMatched
import DGamma.CP5O19SurfaceSpike
import DGamma.CP5O20AllNameSynchronizationSpike
import DGamma.CP5O20SupportedBridgeAssemblySpike
import DGamma.CP5UniqueRawNameInsertions
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Core
import DGamma.Metatheory
import DGamma.R249ClosingFreeDone
import DGamma.R249FixedOrderAlreadySorted
import DGamma.R249IdentityCanonicalEndpoint
import DGamma.R250CommonPrefix
import DGamma.R250MovedSuffix
import DGamma.R250NativeCuts
import DGamma.R250NativeDoneWithBirths
import DGamma.R250NativeEdges
import DGamma.R250NativeEndCut
import DGamma.R250NativeLinearizes
import DGamma.R250NativePairedOrigins
import DGamma.R250PairedBridgeGivenBlocks
import DGamma.R250PairedCapitalGivenBlocks
import DGamma.R250PairedInputs
import DGamma.R250PairedInputsA9
import DGamma.R250PairedNoClosing
import DGamma.R250PairedPlacement
import DGamma.R250PairedReductions
import DGamma.R250PairedTape
import DGamma.R250PairedUnique
import DGamma.R250RightFirstCuts
import DGamma.R251NativeBlocks
import DGamma.R251NativeCapital
import DGamma.R252AppendRoute
import DGamma.R252BringToFront
import DGamma.R252OrderRoute
import DGamma.R252PlanOrderRoute
import DGamma.R252PrefixRoute
import DGamma.R45BareDiamondDisciplineCounterexamplePositive
import Data.Fin
import Data.List
import Data.List.Elem
import Data.Maybe
import Decidable.Decidable
import Decidable.Equality

%default total
%unbound_implicits off

||| On the two real R251 capitals, the producer returns one request over
||| the exact mapped target word. The identity map is proved by R250, not
||| assumed by the selector or silently fixed in its type.
public export
0 r252R251MappedRoute : r252PlanOrderRoute r45NameEq (supportOrder (canonicalSchedule (r251NativeCapital False)))
  (map (renameBackward (currentNameBijection (endpointRenaming (fst r250PairedInputs))))
    (supportOrder (canonicalSchedule (r251NativeCapital True)))) =
  Just (R252OrderNext (map (renameBackward (currentNameBijection (endpointRenaming (fst r250PairedInputs))))
    (supportOrder (canonicalSchedule (r251NativeCapital True)))) R252OrderDone)
r252R251MappedRoute = replace
  {p = \desired => r252PlanOrderRoute r45NameEq (supportOrder (canonicalSchedule (r251NativeCapital False))) desired =
    Just (R252OrderNext desired R252OrderDone)}
  (sym (cong (\rho => map (renameBackward rho) (supportOrder (canonicalSchedule (r251NativeCapital True))))
    (snd (snd r250PairedInputs)))) Refl

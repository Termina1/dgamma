module DGamma.L2R36PlacedPair

import Builtin
import Prelude.Basics
import Prelude.Types
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5RankedEarlyApplicabilitySpike
import DGamma.L2R10OrdinalData
import DGamma.L2R16AnchorStates
import DGamma.L2R30ReleaseRoutes
import DGamma.L2R34Protocol
import DGamma.L2R34Native
import DGamma.L2R34Release
import DGamma.L2R35LeafSuffix
import DGamma.L2R35ObservedOpening
import DGamma.L2R35OriginalNeutralPair
import DGamma.L2R35HistoryBox
import DGamma.L2R36SiblingCells
import DGamma.L2R36ReachedCells
import DGamma.L2R36SupportOrder
import DGamma.L2R36InputCursor
import DGamma.L2R36SiblingInputs
import DGamma.L2R36HistorySplice
import DGamma.L2R36Placement
import Data.DPair
import Data.Fin
import Data.List
import Data.List.Elem
import Data.Maybe
import Decidable.Equality

%default total
%unbound_implicits off

||| One pair of physical trajectories, not an equality of endpoint
||| states. The placement field uses the original AB supportState as
||| required by CanonicalSchedule; the BA order and cells are separate.
public export
record PlacedSiblingPair {0 aEnd, bEnd : SystemState Nat Bool (\key => Unit) Unit String}
  (0 original : Transitions (siblingState 0) aEnd) (0 actual : Transitions (siblingState 0) bEnd) where
  constructor MkPlacedSiblingPair
  placedCursor : ExactInputCursor (fst fixtureDictionaries) original actual
  0 originalFinishedRegistry : SiblingFinishedCells aEnd
  0 actualFinishedRegistry : SiblingFinishedCells bEnd
  0 originalFinishedOrder : LinearizesSupport Nat Bool Unit String (\key => Unit)
    (fst fixtureDictionaries) (snd fixtureDictionaries) aEnd [0,3,4,5]
  0 actualFinishedOrder : LinearizesSupport Nat Bool Unit String (\key => Unit)
    (fst fixtureDictionaries) (snd fixtureDictionaries) bEnd [0,3,4,5]
  0 placedHistories : RoutedHistoryBox (finiteSiblingProtocol [Just True, Just False, Nothing])
    (fst fixtureDictionaries) original actual
  0 placedProductionInput : CanonicalInputPlacement Nat Bool Unit String (\key => Unit)
    (fst fixtureDictionaries) (snd fixtureDictionaries) aEnd [0,3,4,5] original actual

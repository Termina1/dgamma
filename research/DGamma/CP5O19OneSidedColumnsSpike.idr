module DGamma.CP5O19OneSidedColumnsSpike

import DGamma.Core
import DGamma.CP5O19ExpandedCartesianSpike
import DGamma.CP5O19OneSidedRootRowSpike
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP3
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5ConfluenceRankObservationSpike
import DGamma.CP5UniqueRawNameInsertions
import DGamma.CP5O19SurfaceSpike
import DGamma.CP5O19PhysicalOriginSpike
import DGamma.CP5O19CartesianCursorSpike
import DGamma.CP5O19CartesianColumnsSpike
import DGamma.CP5O19CartesianSitePlanSpike
import DGamma.CP5O19CartesianNumericSpike
import DGamma.CP5O19CartesianWordRowSpike
import DGamma.CP5O19CartesianLengthSpike
import DGamma.CP5O19CartesianInsertionSpike
import DGamma.CP5O19AdjacentReplayProducerSpike
import DGamma.CP5O19ReplayObservationSpike
import DGamma.CP5O19MixedRowDispatcherSpike
import DGamma.CP5O19PairObservationSpike
import DGamma.CP5O19ExpandedControlReplaySpike
import DGamma.CP5O19ExpandedControlRowSpike
import DGamma.CP5O19SanctionedOpeningGuardSpike
import DGamma.CP5O19ActualCartesianSpike
import DGamma.CP5RankedEarlyApplicabilitySpike
import Data.List
import Data.Maybe
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

public export
record O19OneSidedBand
  (name, key, world, error : Type) (value : key -> Type) (leftActor, rightActor : name)
  {first, before, last : SystemState name key value world error}
  (source : Transitions first last) (earlier : Transitions first before)
  (leftWord, rightWord, suffixWord : List (Action name key value world error)) where
  constructor MkO19OneSidedBand
  oneBandRightBefore : SystemState name key value world error
  oneBandRightAfter : SystemState name key value world error
  oneBandLeft : Transitions before oneBandRightBefore
  oneBandRight : Transitions oneBandRightBefore oneBandRightAfter
  oneBandSuffix : Transitions oneBandRightAfter last
  0 oneBandExact : appendTransitions earlier (appendTransitions oneBandLeft (appendTransitions oneBandRight oneBandSuffix)) = source
  0 oneBandLeftWord : o19ActionWord oneBandLeft = leftWord
  0 oneBandRightWord : o19ActionWord oneBandRight = rightWord
  0 oneBandSuffixWord : o19ActionWord oneBandSuffix = suffixWord
  0 oneBandLeftClass : O19LocalLabels (O19OwnedPaperLabel leftActor) oneBandLeft
  0 oneBandRightClass : O19LocalLabels (O19OneSidedRightLabel leftActor rightActor) oneBandRight

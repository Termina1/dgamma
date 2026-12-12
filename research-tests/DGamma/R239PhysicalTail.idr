module DGamma.R239PhysicalTail

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.Metatheory
import DGamma.CP5RankedEarlyApplicabilitySpike
import DGamma.R227AttachedRootFrame
import DGamma.R230SerialRootBegin
import DGamma.R230EmptyNeighborFinish
import DGamma.R222SerialReplayR214
import DGamma.R236NativeTape
import DGamma.R237SegmentedReplay
import DGamma.R239SourceTail
import DGamma.R239ReturnedTail
import DGamma.R239ActualEndpoint
import Data.List
import Data.Maybe
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

||| Exact typed occurrence on a real dependent tape, with measured slot and
||| actual rule tag. Equal raw words alone cannot construct this witness.
public export
record R239MeasuredSite
  {name, key, world, error : Type} {value : key -> Type}
  {first, last : SystemState name key value world error}
  (action : Action name key value world error) (tag : RuleTag) (ordinal : Nat)
  (tape : Transitions first last) where
  constructor MkR239MeasuredSite
  actualOccurrence : LocatedActionOccurrence action tape
  0 actualOrdinal : locatedActionOrdinal actualOccurrence = ordinal
  0 actualRule : transitionTag (locatedTransition actualOccurrence) = tag

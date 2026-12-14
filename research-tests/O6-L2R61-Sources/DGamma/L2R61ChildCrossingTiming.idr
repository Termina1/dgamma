module DGamma.L2R61ChildCrossingTiming

import Data.List
import Data.Nat
import Decidable.Equality
import DGamma.Coeffects
import DGamma.Calculus
import DGamma.Metatheory
import DGamma.CP3

%default total
%unbound_implicits off

||| Global reached timings of the two lives that physically change order.
||| These are actual oriented native occurrences, with Begin/Finish slots.
public export
record ChildCrossingTiming {key, world, error : Type} {value : key -> Type}
  {first, oldEnd, newEnd : SystemState Nat key value world error}
  (oldTape : Transitions first oldEnd) (newTape : Transitions first newEnd) where
  constructor MkChildCrossingTiming
  oldChildBegin : LocatedActionOccurrence (LBegin 3) oldTape
  oldChildFinish : LocatedActionOccurrence (LAdvance 3) oldTape
  newChildBegin : LocatedActionOccurrence (LBegin 3) newTape
  newChildFinish : LocatedActionOccurrence (LAdvance 3) newTape
  oldFourBegin : LocatedActionOccurrence (LBegin 4) oldTape
  oldFourFinish : LocatedActionOccurrence (LAdvance 4) oldTape
  newFourBegin : LocatedActionOccurrence (LBegin 4) newTape
  newFourFinish : LocatedActionOccurrence (LAdvance 4) newTape
  0 oldChildBeginAt : locatedActionOrdinal oldChildBegin = 18
  0 oldChildFinishAt : locatedActionOrdinal oldChildFinish = 19
  0 newChildBeginAt : locatedActionOrdinal newChildBegin = 16
  0 newChildFinishAt : locatedActionOrdinal newChildFinish = 17
  0 oldFourBeginAt : locatedActionOrdinal oldFourBegin = 16
  0 oldFourFinishAt : locatedActionOrdinal oldFourFinish = 17
  0 newFourBeginAt : locatedActionOrdinal newFourBegin = 18
  0 newFourFinishAt : locatedActionOrdinal newFourFinish = 19
  0 childGlobalEarlier : LT (locatedActionOrdinal newChildBegin) (locatedActionOrdinal oldChildBegin)

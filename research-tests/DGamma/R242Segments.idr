module DGamma.R242Segments

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.Metatheory
import DGamma.R222SerialCheckedReplay
import Decidable.Equality

%default total
%unbound_implicits off

||| Literal reached segments, cut at the end of the retained source prefix.
||| The lifecycle pair is one segment, the inserted root is the next, and
||| the remaining tape has the original tail's executable request word.
public export
record R242ThreeSegments
  (name, key, world, error : Type) (value : key -> Type)
  (nameEq : DecEq name) (keyEq : DecEq key)
  {initial, cut, oldTailStart, originalEnd, reachedEnd : SystemState name key value world error}
  (front : Transitions initial cut) (originalTail : Transitions oldTailStart originalEnd)
  (actor, root : name) (component : Component key value world error)
  (reached : Transitions initial reachedEnd) where
  constructor MkR242ThreeSegments
  segmentOpeningEnd : SystemState name key value world error
  segmentLifeEnd : SystemState name key value world error
  segmentRootEnd : SystemState name key value world error
  segmentOpening : Transition cut segmentOpeningEnd
  segmentFinishing : Transition segmentOpeningEnd segmentLifeEnd
  segmentRoot : Transition segmentLifeEnd segmentRootEnd
  segmentSuffix : Transitions segmentRootEnd reachedEnd
  0 segmentAssembly : appendTransitions front
    (MoreTransitions segmentOpening (MoreTransitions segmentFinishing (MoreTransitions segmentRoot segmentSuffix))) = reached
  0 segmentAligned : AlignedTransitions name key world error value nameEq keyEq
    (MoreTransitions segmentOpening (MoreTransitions segmentFinishing (MoreTransitions segmentRoot segmentSuffix)))
  0 segmentOpeningAction : transitionAction segmentOpening = LBegin actor
  0 segmentOpeningTag : transitionTag segmentOpening = LBeginTag
  0 segmentFinishingAction : transitionAction segmentFinishing = LAdvance actor
  0 segmentFinishingTag : transitionTag segmentFinishing = LFinishTag
  0 segmentRootAction : transitionAction segmentRoot = OInsert root Root component
  0 segmentRootTag : transitionTag segmentRoot = OInsertTag
  0 segmentSuffixRequests : macroNativeWord segmentSuffix = macroNativeWord originalTail

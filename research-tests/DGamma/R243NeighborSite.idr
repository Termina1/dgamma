module DGamma.R243NeighborSite

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.Metatheory
import DGamma.R242Segments
import Decidable.Equality

%default total
%unbound_implicits off

||| Locates the production block at the physical cuts of the supplied
||| segments. The equality exposes the exact dependent cells and tapes.
public export
record R243NeighborSite
  (name, key, world, error : Type) (value : key -> Type)
  (nameEq : DecEq name) (keyEq : DecEq key)
  {initial, cut, oldTailStart, originalEnd, reachedEnd : SystemState name key value world error}
  (front : Transitions initial cut) (originalTail : Transitions oldTailStart originalEnd)
  (actor, root : name) (component : Component key value world error)
  {reached : Transitions initial reachedEnd}
  (segments : R242ThreeSegments name key world error value nameEq keyEq front originalTail actor root component reached) where
  constructor MkR243NeighborSite
  neighborBlock : LocatedOpenEpisodeBlock name key world error value nameEq keyEq actor reached
  0 neighborExactSite :
    the (pre : SystemState name key value world error **
         opened : SystemState name key value world error **
         closed : SystemState name key value world error **
         (Transitions initial pre, Transition pre opened, Transitions opened closed, Transitions closed reachedEnd))
      (blockPreStart neighborBlock ** blockStart neighborBlock ** blockEnd neighborBlock **
        (traceBeforeBlock neighborBlock, beginTransition (blockOpening neighborBlock), blockBody neighborBlock, traceAfterBlock neighborBlock)) =
    (cut ** segmentOpeningEnd segments ** segmentLifeEnd segments **
      (front, segmentOpening segments, MoreTransitions (segmentFinishing segments) NoTransitions,
       MoreTransitions (segmentRoot segments) (segmentSuffix segments)))

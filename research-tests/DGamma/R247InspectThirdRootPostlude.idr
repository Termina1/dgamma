module DGamma.R247InspectThirdRootPostlude

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.R242Segments
import DGamma.R243OwnerBoundary
import DGamma.R244TerminalSwap
import DGamma.R246ThirdRootPosition
import DGamma.R247InspectOneRootBundle
import DGamma.R247InspectOwnerCore
import Decidable.Equality

%default total
%unbound_implicits off

||| Independently inspect a release on the actual retained pre-terminal
||| core and a whole one-birth ordered postlude starting at the third
||| tape's true root. Nothing is returned if any of the later native
||| cells cannot be attached to that roster. The crossed band separates
||| these slices: this is not a contiguous owner block.
public export
0 r247InspectThirdRootPostlude :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} -> (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  {initial, coreStart, cut, oldTailStart, originalEnd, reachedEnd : SystemState name key value world error} ->
  {earlier : Transitions initial coreStart} -> {core : Transitions coreStart cut} ->
  {originalTail : Transitions oldTailStart originalEnd} -> {actor : name} -> (owner, root : name) -> (component : Component key value world error) ->
  {reached : Transitions initial reachedEnd} ->
  (segments : R242ThreeSegments name key world error value nameEq keyEq (appendTransitions earlier core)
    originalTail actor root component reached) ->
  (node : R244TerminalSwap name key world error value protocol nameEq keyEq earlier core originalTail actor root component segments) ->
  Maybe (birth : LocatedActionOccurrence (OInsert root Root component) (swappedTrace (terminalResult node)) **
    (locatedActionOrdinal birth = S (S (transitionCount (appendTransitions earlier core))),
     ActorLifecycleCore nameEq owner (ownerBeforeLast (terminalBoundary node)),
     AttachedRelease name key world error value nameEq owner (ownerBeforeLast (terminalBoundary node)) component,
     OrderedForcedRootBundle nameEq owner (ownerBeforeLast (terminalBoundary node)) []
      (MoreTransitions (locatedTransition birth) (afterActionOccurrence birth))))
r247InspectThirdRootPostlude nameEq keyEq owner root component segments node =
  case r247InspectOwnerCore nameEq owner (ownerBeforeLast (terminalBoundary node)) of
    Nothing => Nothing
    Just owned => case r246ThirdRootPosition segments node of
      (birth ** coordinate) => case r247InspectOneRootBundle nameEq keyEq owner root component (ownerBeforeLast (terminalBoundary node))
          (locatedTransition birth) (afterActionOccurrence birth) (locatedAction birth) of
        Nothing => Nothing
        Just (release, ordered) => Just (birth ** (coordinate, owned, release, ordered))

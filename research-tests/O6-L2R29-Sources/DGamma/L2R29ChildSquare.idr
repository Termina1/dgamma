module DGamma.L2R29ChildSquare

import Builtin
import Prelude.Basics
import Prelude.Types
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP3
import DGamma.CP4DeletionBoundaryDeleted
import DGamma.CP4ProgressNoDeadlock
import DGamma.CP4RuntimeBindings
import DGamma.L2R2CheckedSnapshot
import DGamma.L2R3RemoveDispatch
import DGamma.L2R5Extensional
import DGamma.L2R10PhaseScan
import DGamma.L2R18NativePassage
import Data.List
import Data.Maybe
import Decidable.Equality

%default total
%unbound_implicits off

||| One local transposition of two checked CHILD controls. The alternative
||| owns both real new edges, and compares endpoints extensionally only.
public export
record InternalControlSquare (name, key, world, error : Type) (value : key -> Type)
  (ne : DecEq name) (early, late : Action name key value world error)
  {source, originalEnd : SystemState name key value world error}
  (original : Transitions source originalEnd) where
  constructor MkInternalControlSquare
  oppositeMiddle : SystemState name key value world error
  oppositeEnd : SystemState name key value world error
  oppositeFirst : Transition source oppositeMiddle
  oppositeSecond : Transition oppositeMiddle oppositeEnd
  0 oppositeFirstLabel : transitionAction oppositeFirst = late
  0 oppositeSecondLabel : transitionAction oppositeSecond = early
  0 squarePreservesExternal : SameExternalOrchestration ne original
    (MoreTransitions oppositeFirst (MoreTransitions oppositeSecond NoTransitions))
  0 squareObservation : runtimeSnapshot originalEnd = runtimeSnapshot oppositeEnd
  0 squarePreservesEndpoint : RegistryExtensional name key world error value ne originalEnd oppositeEnd

||| A present independently observed sibling can be retired now. No target
||| equation or target validity is an input.
export
0 retireAtPresent : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (actor : name) -> (ambient : world) ->
  (source : Registry name key value world error) -> (fiber : Fiber name key value world error) ->
  (0 found : lookupFiber {name} {key} {world} {error} {value} @{ne} actor source = Just fiber) ->
  applyAction {name} {key} {world} {error} {value} @{ne} @{ke} (ORetire actor) (MkSystemState ambient source) =
    Just (ORetireTag, MkSystemState ambient (replaceBinding @{ne} actor (retireFiber fiber) source))
retireAtPresent ne ke actor ambient source fiber found = rewrite found in Refl

||| Evidence about each of four actual edge sources makes a local pair
||| external-input-free on both sides, independent of endpoint agreement.
export
0 internalPairsExternal : {name, key, world, error : Type} -> {value : key -> Type} ->
  {source, middleL, endL, middleR, endR : SystemState name key value world error} ->
  (ne : DecEq name) -> (parent : name) ->
  (left1 : Transition source middleL) -> (left2 : Transition middleL endL) ->
  (right1 : Transition source middleR) -> (right2 : Transition middleR endR) ->
  (0 l1 : phaseActionOwner ne source (transitionAction left1) = Just parent) ->
  (0 l2 : phaseActionOwner ne middleL (transitionAction left2) = Just parent) ->
  (0 r1 : phaseActionOwner ne source (transitionAction right1) = Just parent) ->
  (0 r2 : phaseActionOwner ne middleR (transitionAction right2) = Just parent) ->
  SameExternalOrchestration ne (MoreTransitions left1 (MoreTransitions left2 NoTransitions))
    (MoreTransitions right1 (MoreTransitions right2 NoTransitions))
internalPairsExternal ne parent left1 left2 right1 right2 l1 l2 r1 r2 =
  SkipLeftInternal left1 (MoreTransitions left2 NoTransitions)
    (\root => absurd (trans (sym (rootInputHasNoPhaseOwner ne left1 root)) l1))
    (SkipLeftInternal left2 NoTransitions
      (\root => absurd (trans (sym (rootInputHasNoPhaseOwner ne left2 root)) l2))
      (SkipRightInternal right1 (MoreTransitions right2 NoTransitions)
        (\root => absurd (trans (sym (rootInputHasNoPhaseOwner ne right1 root)) r1))
        (SkipRightInternal right2 NoTransitions
          (\root => absurd (trans (sym (rootInputHasNoPhaseOwner ne right2 root)) r2))
          SameExternalOrchestrationEnd)))

||| The control owner is the actual observed binding's parent, not the raw
||| label. Retirement and removal reduce to the same owner observation.
export
0 controlOwnerAtLookup : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (source : SystemState name key value world error) -> (child : name) ->
  (fiber : Fiber name key value world error) ->
  (0 found : lookupFiber {name} {key} {world} {error} {value} @{ne} child (registry source) = Just fiber) ->
  phaseActionOwner {name} {key} {world} {error} {value} ne source (ORetire child) = phaseParentOwner (fiberParent fiber)
controlOwnerAtLookup ne source child fiber found = rewrite found in Refl

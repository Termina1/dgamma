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

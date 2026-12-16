module DGamma.L2R32NativeBarriers

import Builtin
import Prelude.Basics
import Prelude.Types
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP3
import DGamma.CP4DeletionSelectedForeignOrchestration
import DGamma.L2R7Classifier
import DGamma.L2R28BlockedInsert
import DGamma.L2R29Occupancy
import DGamma.L2R32ProductionCut
import Data.List
import Data.List.Elem
import Data.Maybe
import Decidable.Equality

%default total
%unbound_implicits off

||| Use the native checked insertion guard, at its own writer dictionaries.
export
0 nativeProductionRootGuard : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (root : name) -> (comp : Component key value world error) ->
  (before, after : SystemState name key value world error) -> (tag : RuleTag) ->
  (0 native : checkedApplyAction {name} {key} {world} {error} {value} @{ne} @{ke} (OInsert root Root comp) before = Just (tag, after)) ->
  (DGamma.CP3.rootDeclaredProvisionsFree name key world error value ke comp before = True,
   lookupFiber {name} {key} {world} {error} {value} @{ne} root (registry before) = Nothing)
nativeProductionRootGuard ne ke root comp (MkSystemState ambient source) after tag native =
  case foreignInsertPlanView ne ke root Root comp ambient source tag after
    (checkedActionProjects ne ke (OInsert root Root comp) (MkSystemState ambient source) after tag native) of
    MkForeignInsertPlanView absent free => (free, absent)

||| Shared declarations imply a positive overlap in the orientation used
||| by the frozen insertion guard (incoming component first).
export
0 sharedKeyOverlaps : {key : Type} -> (ke : DecEq key) -> (incoming, held : CoeffectSpec key) ->
  (shared : key) -> (0 inIncoming : Elem shared (dependencies incoming)) ->
  (0 inHeld : Elem shared (dependencies held)) -> provisionOverlap @{ke} incoming held = True
sharedKeyOverlaps ke incoming held shared inIncoming inHeld =
  anyMappedMember id (\item => elemDec @{ke} item (dependencies held))
    (dependencies incoming) shared (elemMap id inIncoming) (seen (elemDec @{ke} shared (dependencies held)) Refl)
  where
    0 seen : (bit : Bool) -> (0 equation : elemDec @{ke} shared (dependencies held) = bit) -> bit = True
    seen False equation = absurd (elemDecFalseNotElem @{ke} shared (dependencies held) equation inHeld)
    seen True equation = Refl

||| Use the declaration in the actual Remove source. Retirement and
||| installation do not affect this premise; runtime provisions are unused.
export
0 beforeRemoveBlocksBirth : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (child : name) -> (comp : Component key value world error) ->
  {first, before, current : SystemState name key value world error} ->
  (beforeLast : Transitions first before) -> (edge : Transition before current) ->
  (0 removes : transitionAction edge = ORemove child) ->
  (fiber : Fiber name key value world error) -> (0 found : lookupFiber @{ne} child (registry before) = Just fiber) ->
  (shared : key) -> (0 incoming : Elem shared (dependencies (componentProvisions comp))) ->
  (0 held : Elem shared (dependencies (componentProvisions (fiberComponent fiber)))) ->
  ProductionBirthBarrier ne ke comp (appendTransitions beforeLast (MoreTransitions edge NoTransitions))
beforeRemoveBlocksBirth ne ke child comp {before} beforeLast edge removes fiber found shared incoming held =
  AfterProductionBarrier beforeLast edge (Left (memberBlocksProvisions ke (componentProvisions comp) child fiber
    (registryFibers (registry before)) (lookupFiberInRegistryEntries ne (registry before) child fiber found)
    (sharedKeyOverlaps ke (componentProvisions comp) (componentProvisions (fiberComponent fiber)) shared incoming held)))

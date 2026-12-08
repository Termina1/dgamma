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

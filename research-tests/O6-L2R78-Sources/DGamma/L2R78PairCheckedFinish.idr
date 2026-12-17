module DGamma.L2R78PairCheckedFinish

import Data.DPair
import Data.List
import Data.Maybe
import Decidable.Equality
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP4RuntimeBindings
import DGamma.L2R14ActionShapes
import DGamma.L2R71InactiveInsertFrame
import DGamma.L2R71CapabilityPointwise
import DGamma.L2R71PairedFinishShape
import DGamma.L2R78NativeRootQueries
import DGamma.L2R78TargetFromProviderFrame

%default total
%unbound_implicits off

||| Compare the two real checked Finishes. The common actor row comes from
||| the real opening; the checked inactive Root preserves the actor and
||| ambient, provider selection, and values of the committed capability.
export
0 pairCheckedFinish : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (actor, root : name) -> (0 foreign : Not (actor = root)) ->
  (comp : Component key value world error) -> (old, new : SystemState name key value world error) ->
  (row : Fiber name key value world error) -> (0 found : lookupFiber @{ne} actor (registry old) = Just row) ->
  (0 inserted : checkedApplyAction @{ne} @{ke} (OInsert root Root comp) old = Just (OInsertTag, new)) ->
  (oldEnd, newEnd : SystemState name key value world error) ->
  (0 left : checkedApplyAction @{ne} @{ke} (LAdvance actor) old = Just (LFinishTag, oldEnd)) ->
  (0 right : checkedApplyAction @{ne} @{ke} (LAdvance actor) new = Just (LFinishTag, newEnd)) ->
  (ambient : world ** payload : Fiber name key value world error **
    (NativeActionShape name key world error value ne ke (LAdvance actor) old LFinishTag
       (MkRuntimeSnapshot ambient (replaceEntries @{ne} actor payload (bindings (registry old)))),
     NativeActionShape name key world error value ne ke (LAdvance actor) new LFinishTag
       (MkRuntimeSnapshot ambient (replaceEntries @{ne} actor payload (bindings (registry new))))))
pairCheckedFinish {name} {key} {world} {error} {value} ne ke actor root foreign comp
    (MkSystemState air cells) (MkSystemState otherAir otherCells) row found inserted oldEnd newEnd left right =
  case inactiveInsertFrame ne ke actor root foreign Root comp (MkSystemState air cells) (MkSystemState otherAir otherCells) row inserted of
    (ambientFrame, rowFrame, _) => case nativeRootQueries ne ke root comp (MkSystemState air cells) (MkSystemState otherAir otherCells) inserted of
      (providers, values) => case ambientFrame of
        Refl => pairedFinishShape ne ke actor air cells otherCells row found (trans rowFrame found)
          (targetFromProviderFrame ne ke row cells otherCells providers)
          (capabilityPointwise ne ke otherCells cells values (dependencies (componentDependencies (fiberComponent row))))
          oldEnd newEnd left right

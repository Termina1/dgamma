module DGamma.L2R80PairYieldFinishes

import Data.DPair
import Data.List
import Data.Maybe
import Decidable.Equality
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP5AvailabilityAwarePlacement
import DGamma.CP4RuntimeBindings
import DGamma.L2R14ActionShapes
import DGamma.L2R71PairedFinishShape
import DGamma.L2R71CapabilityPointwise
import DGamma.L2R78TargetFromProviderFrame

%default total
%unbound_implicits off

||| Use the actual pair of Finish checks at their reached Begin targets.
||| Provider and committed-value hypotheses are pointwise observations,
||| not equality of the ordered registries.
export
0 pairYieldFinishes : {name, key, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (actor : name) ->
  (a, b, afterA, afterB : SystemState name key value Unit error) -> (begun : Fiber name key value Unit error) ->
  (0 oldFound : lookupFiber @{ne} {name} {key} {world = Unit} {error} {value} actor (registry a) = Just begun) ->
  (0 newFound : lookupFiber @{ne} {name} {key} {world = Unit} {error} {value} actor (registry b) = Just begun) ->
  (0 providers : (wanted : key) -> providerOf @{ne} @{ke} {name} {key} {world = Unit} {error} {value} wanted (registry b) =
    providerOf @{ne} @{ke} {name} {key} {world = Unit} {error} {value} wanted (registry a)) ->
  (0 values : (provider : name) -> (wanted : key) -> valueFromProvider @{ne} @{ke} {name} {key} {world = Unit} {error} {value} provider wanted (registry b) =
    valueFromProvider @{ne} @{ke} {name} {key} {world = Unit} {error} {value} provider wanted (registry a)) ->
  (0 oldChecked : checkedApplyAction @{ne} @{ke} (LAdvance actor) a = Just (LFinishTag, afterA)) ->
  (0 newChecked : checkedApplyAction @{ne} @{ke} (LAdvance actor) b = Just (LFinishTag, afterB)) ->
  (finished : Fiber name key value Unit error **
    (NativeActionShape name key Unit error value ne ke (LAdvance actor) a LFinishTag
       (MkRuntimeSnapshot () (replaceEntries @{ne} actor finished (bindings (registry a)))),
     NativeActionShape name key Unit error value ne ke (LAdvance actor) b LFinishTag
       (MkRuntimeSnapshot () (replaceEntries @{ne} actor finished (bindings (registry b))))))
pairYieldFinishes ne ke actor (MkSystemState () ac) (MkSystemState () bc) afterA afterB begun
    oldFound newFound providers values oldChecked newChecked =
  case pairedFinishShape ne ke actor () ac bc begun oldFound newFound (targetFromProviderFrame ne ke begun ac bc providers)
    (capabilityPointwise ne ke bc ac values (dependencies (componentDependencies (fiberComponent begun))))
    afterA afterB oldChecked newChecked of
    (() ** finished ** shapes) => (finished ** shapes)

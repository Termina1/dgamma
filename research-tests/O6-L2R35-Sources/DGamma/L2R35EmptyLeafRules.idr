module DGamma.L2R35EmptyLeafRules

import Builtin
import Prelude.Basics
import Prelude.Interfaces
import Prelude.Types
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP4ProgressNoDeadlock
import DGamma.CP5RankedEarlyApplicabilitySpike
import Data.List
import Data.List.Elem
import Data.Maybe
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| Inspect the actual output of an admitted opening. This reads the actor
||| from the returned registry, using the raw rule and deterministic outcome,
||| not a comparison of the fixture's whole computed SystemState values.
export
0 emptyLeafOpeningLookup : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (actor : name) ->
  (parent : Parent name) -> (provisions : CoeffectSpec key) ->
  (before : SystemState name key value world error) ->
  (0 occupied : lookupFiber {name} {key} {world} {error} {value} @{ne} actor (registry before) =
    Just (freshFiber (MkComponent (MkCoeffectSpec [] UniqueNil) provisions []) parent)) ->
  (opening : CheckedEarlyApplication name key world error value ne ke before (LBegin actor) LBeginTag) ->
  lookupFiber {name} {key} {world} {error} {value} @{ne} actor (registry (earlyApplicationFinal opening)) =
    Just (setFiberLifecycle (freshFiber (MkComponent (MkCoeffectSpec [] UniqueNil) provisions []) parent)
      (Reloading [] id EmptyView))
emptyLeafOpeningLookup {name} {key} {world} {error} {value}
  ne ke actor parent provisions before occupied opening =
    replace {p = \state => lookupFiber {name} {key} {world} {error} {value} @{ne} actor (registry state) = Just openingFiber}
      successorIsObserved (stored (registry before) occupied)
  where
    base : Fiber name key value world error
    base = freshFiber (MkComponent (MkCoeffectSpec [] UniqueNil) provisions []) parent
    openingFiber : Fiber name key value world error
    openingFiber = setFiberLifecycle base (Reloading [] id EmptyView)
    afterReplace : SystemState name key value world error
    afterReplace = MkSystemState (worldState before) (replaceBinding @{ne} actor openingFiber (registry before))
    0 rawFromCell : applyAction @{ne} @{ke} (LBegin actor) before = Just (LBeginTag, afterReplace)
    rawFromCell = rewrite occupied in Refl
    0 successorIsObserved : afterReplace = earlyApplicationFinal opening
    successorIsObserved = cong snd (justInjective (trans (sym rawFromCell)
      (checkedActionProjects ne ke (LBegin actor) before (earlyApplicationFinal opening) LBeginTag
        (earlyApplicationChecked opening))))
    0 stored : (cells : Registry name key value world error) ->
      (0 found : lookupFiber {name} {key} {world} {error} {value} @{ne} actor cells = Just base) ->
      lookupFiber {name} {key} {world} {error} {value} @{ne} actor (replaceBinding @{ne} actor openingFiber cells) = Just openingFiber
    stored (MkCoeffectContext entries _) found = lookupReplaceEntries @{ne} actor base openingFiber entries found

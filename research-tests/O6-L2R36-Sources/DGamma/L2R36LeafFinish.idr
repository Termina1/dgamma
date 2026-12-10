module DGamma.L2R36LeafFinish

import Builtin
import Prelude.Basics
import Prelude.Types
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP4ProgressNoDeadlock
import DGamma.CP5RankedEarlyApplicabilitySpike
import DGamma.L2R35EmptyLeafRules
import DGamma.L2R35LeafSuffix
import Data.List
import Data.List.Elem
import Data.Maybe
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| Inspect just the selected fiber in the checked closing result. The
||| intermediate cut is the one indexed by the supplied native Begin.
export
0 singletonLeafFinishedLookup : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (actor : name) ->
  (parent : Parent name) -> (provisions : CoeffectSpec key) ->
  {0 start, end : SystemState name key value world error} ->
  (0 occupied : lookupFiber {name} {key} {world} {error} {value} @{ne} actor (registry start) =
    Just (freshFiber (MkComponent (MkCoeffectSpec [] UniqueNil) provisions []) parent)) ->
  EmptyLeafLife {name} {key} {world} {error} {value} ne ke [actor] start end ->
  lookupFiber {name} {key} {world} {error} {value} @{ne} actor (registry end) =
    Just (setFiberLifecycle (freshFiber (MkComponent (MkCoeffectSpec [] UniqueNil) provisions []) parent)
      (Active id EmptyView))
singletonLeafFinishedLookup {name} {key} {world} {error} {value} ne ke actor parent provisions
    {start} {end} occupied (LeafLifeThen {opened} _ starts finishes LeafLifeDone) =
  trans (sym (cong readPair (justInjective (trans (sym rawOneWrite)
    (checkedActionProjects ne ke (LAdvance actor) opened end LFinishTag finishes)))))
    (stored (registry opened) foundOpen)
  where
    base : Fiber name key value world error
    base = freshFiber (MkComponent (MkCoeffectSpec [] UniqueNil) provisions []) parent
    active : Fiber name key value world error
    active = setFiberLifecycle base (Active id EmptyView)
    reloading : Fiber name key value world error
    reloading = setFiberLifecycle base (Reloading [] id EmptyView)
    0 foundOpen : lookupFiber {name} {key} {world} {error} {value} @{ne} actor (registry opened) = Just reloading
    foundOpen = emptyLeafOpeningLookup ne ke actor parent provisions start occupied (MkCheckedEarlyApplication opened starts)
    0 rawOneWrite : applyAction @{ne} @{ke} (LAdvance actor) opened =
      Just (LFinishTag, MkSystemState (worldState opened) (replaceBinding @{ne} actor active (registry opened)))
    rawOneWrite = rewrite foundOpen in Refl
    0 readPair : (RuleTag, SystemState name key value world error) -> Maybe (Fiber name key value world error)
    readPair (_, state) = lookupFiber {name} {key} {world} {error} {value} @{ne} actor (registry state)
    0 stored : (cells : Registry name key value world error) ->
      (0 found : lookupFiber {name} {key} {world} {error} {value} @{ne} actor cells = Just reloading) ->
      lookupFiber {name} {key} {world} {error} {value} @{ne} actor (replaceBinding @{ne} actor active cells) = Just active
    stored (MkCoeffectContext entries _) found = lookupReplaceEntries @{ne} actor reloading active entries found

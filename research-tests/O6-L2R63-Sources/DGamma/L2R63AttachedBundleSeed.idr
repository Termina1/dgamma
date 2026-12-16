module DGamma.L2R63AttachedBundleSeed

import Data.DPair
import Data.List
import Data.List.Elem
import Decidable.Equality
import DGamma.Coeffects
import DGamma.Calculus
import DGamma.Metatheory
import DGamma.CP3

%default total
%unbound_implicits off

||| A nonempty production attached bundle with EMPTY prior-root history
||| must start with a key-bearing seed, not a pure external insertion
||| promoted only by a scheduling priority.
export
0 attachedBundleSeed : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {actor : name} ->
  {0 first, coreEnd, before, middle, last : SystemState name key value world error} ->
  {core : Transitions first coreEnd} ->
  (edge : Transition before middle) -> (rest : Transitions middle last) ->
  (0 forced : OrderedForcedRootBundle ne actor core [] (MoreTransitions edge rest)) ->
  (root : name ** component : Component key value world error ** wanted : key **
    (transitionAction edge = OInsert root Root component, Elem wanted (dependencies (componentProvisions component))))
attachedBundleSeed _ _ (ForcedBundleInsert root component _ _ label (KeyReleased release) _) =
  (root ** component ** sharedProvision release ** (label, rootDeclares release))
attachedBundleSeed _ _ (ForcedBundleInsert _ _ _ _ _ (EarlierForcedRoot none) _) = absurd none
attachedBundleSeed _ _ (ForcedBundleRetire _ _ _ _ none _ _ _ _) = absurd none
attachedBundleSeed _ _ (ForcedBundleRemove _ _ _ _ none _ _ _ _) = absurd none

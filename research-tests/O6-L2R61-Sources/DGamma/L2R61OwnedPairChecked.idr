module DGamma.L2R61OwnedPairChecked

import Data.List
import Data.List.Elem
import Decidable.Decidable
import Data.Maybe
import Decidable.Equality
import DGamma.Coeffects
import DGamma.Calculus
import DGamma.Metatheory
import DGamma.CP4ProgressNoDeadlock
import DGamma.L2R35LeafSuffix

%default total
%unbound_implicits off

||| Turn two host evaluator equations into a real native lifecycle pair.
||| The monitor proof of the reached intermediate comes from the actual
||| Begin, not a separately supplied next state's validity.
export
0 ownedPairChecked : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (actor : name) ->
  (source, opened, finished : SystemState name key value world error) ->
  (0 valid : registryWellFormed @{ne} @{ke} source = True) ->
  (0 openRaw : applyAction {name} {key} {world} {error} {value} @{ne} @{ke} (LBegin actor) source = Just (LBeginTag, opened)) ->
  (0 closeRaw : applyAction {name} {key} {world} {error} {value} @{ne} @{ke} (LAdvance actor) opened = Just (LFinishTag, finished)) ->
  EmptyLeafLife ne ke [actor] source finished
ownedPairChecked ne ke actor source opened finished valid openRaw closeRaw =
  LeafLifeThen actor openChecked (checkedFromRaw ne ke (LAdvance actor) opened finished LFinishTag
    (checkedActionTargetValid ne ke (LBegin actor) source opened LBeginTag openChecked) closeRaw) LeafLifeDone
  where
    0 openChecked : checkedApplyAction {name} {key} {world} {error} {value} @{ne} @{ke} (LBegin actor) source = Just (LBeginTag, opened)
    openChecked = checkedFromRaw ne ke (LBegin actor) source opened LBeginTag valid openRaw

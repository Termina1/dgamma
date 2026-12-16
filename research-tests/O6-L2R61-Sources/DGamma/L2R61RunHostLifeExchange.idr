module DGamma.L2R61RunHostLifeExchange

import Data.DPair
import Data.List
import Data.List.Elem
import Data.Maybe
import Decidable.Equality
import Decidable.Decidable
import DGamma.Coeffects
import DGamma.Calculus
import DGamma.CP4RuntimeBindings
import DGamma.L2R35LeafSuffix
import DGamma.L2R61OwnedHostLife
import DGamma.L2R61RunOwnedHostLife
import DGamma.L2R61ForeignDoubleWrite
import DGamma.L2R61DoubleReplaceSnapshot
import DGamma.L2R61DoubleWritesCrossing
import DGamma.L2R61AppendLeafLife
import DGamma.L2R61LeafLifeValidity

%default total
%unbound_implicits off

||| Run both orders of two distinct owner lives. The second life in
||| each order is driven by the foreign row read at the reached cut;
||| neither tape, target validity, nor endpoint equality is an input.
export
0 runHostLifeExchange : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {left, right : name} -> {ambient : world} ->
  (ours : OwnedHostLife {name} {key} {world} {error} {value} ne ke left ambient) ->
  (theirs : OwnedHostLife {name} {key} {world} {error} {value} ne ke right ambient) ->
  (cells : Registry name key value world error) -> (0 apart : Not (left = right)) ->
  (0 readLeft : lookupFiber {name} {key} {world} {error} {value} @{ne} left cells = Just (hostInitial ours)) ->
  (0 readRight : lookupFiber {name} {key} {world} {error} {value} @{ne} right cells = Just (hostInitial theirs)) ->
  (0 valid : registryWellFormed {name} {key} {world} {error} {value} @{ne} @{ke} (MkSystemState {name} {key} {world} {error} {value} ambient cells) = True) ->
  (oldEnd : SystemState name key value world error ** newEnd : SystemState name key value world error **
    (EmptyLeafLife {name} {key} {world} {error} {value} ne ke [left,right] (MkSystemState {name} {key} {world} {error} {value} ambient cells) oldEnd,
     EmptyLeafLife {name} {key} {world} {error} {value} ne ke [right,left] (MkSystemState {name} {key} {world} {error} {value} ambient cells) newEnd,
     runtimeSnapshot oldEnd = runtimeSnapshot newEnd))
runHostLifeExchange {name} {key} {world} {error} {value} {ne} {ke} {left} {right} {ambient} ours theirs cells apart readLeft readRight valid =
  (MkSystemState {name} {key} {world} {error} {value} ambient leftRight ** MkSystemState {name} {key} {world} {error} {value} ambient rightLeft **
    (appendLeafLife leftFirst rightSecond, appendLeafLife rightFirst leftSecond, exact))
  where
    putLeft, putRight : Registry name key value world error -> Registry name key value world error
    putLeft c = replaceBinding {key = name} {value = FiberAt name key value world error} @{ne} left (hostDone ours) (replaceBinding {key = name} {value = FiberAt name key value world error} @{ne} left (hostOpened ours) c)
    putRight c = replaceBinding {key = name} {value = FiberAt name key value world error} @{ne} right (hostDone theirs) (replaceBinding {key = name} {value = FiberAt name key value world error} @{ne} right (hostOpened theirs) c)

    leftOnly, rightOnly, leftRight, rightLeft : Registry name key value world error
    leftOnly = putLeft cells
    rightOnly = putRight cells
    leftRight = putRight leftOnly
    rightLeft = putLeft rightOnly

    0 leftFirst : EmptyLeafLife {name} {key} {world} {error} {value} ne ke [left] (MkSystemState {name} {key} {world} {error} {value} ambient cells) (MkSystemState {name} {key} {world} {error} {value} ambient leftOnly)
    leftFirst = runOwnedHostLife ours cells readLeft valid

    0 rightFirst : EmptyLeafLife {name} {key} {world} {error} {value} ne ke [right] (MkSystemState {name} {key} {world} {error} {value} ambient cells) (MkSystemState {name} {key} {world} {error} {value} ambient rightOnly)
    rightFirst = runOwnedHostLife theirs cells readRight valid

    0 rightSecond : EmptyLeafLife {name} {key} {world} {error} {value} ne ke [right] (MkSystemState {name} {key} {world} {error} {value} ambient leftOnly) (MkSystemState {name} {key} {world} {error} {value} ambient leftRight)
    rightSecond = runOwnedHostLife theirs leftOnly
      (trans (foreignDoubleWrite ne right left (\same => apart (sym same)) (hostOpened ours) (hostDone ours) cells) readRight)
      (leafLifeValidity ne ke leftFirst valid)

    0 leftSecond : EmptyLeafLife {name} {key} {world} {error} {value} ne ke [left] (MkSystemState {name} {key} {world} {error} {value} ambient rightOnly) (MkSystemState {name} {key} {world} {error} {value} ambient rightLeft)
    leftSecond = runOwnedHostLife ours rightOnly
      (trans (foreignDoubleWrite ne left right apart (hostOpened theirs) (hostDone theirs) cells) readLeft)
      (leafLifeValidity ne ke rightFirst valid)

    entriesLeft, entriesRight : List (Binding name (FiberAt name key value world error)) ->
      List (Binding name (FiberAt name key value world error))
    entriesLeft e = replaceEntries {key = name} {value = FiberAt name key value world error} @{ne} left (hostDone ours) (replaceEntries {key = name} {value = FiberAt name key value world error} @{ne} left (hostOpened ours) e)
    entriesRight e = replaceEntries {key = name} {value = FiberAt name key value world error} @{ne} right (hostDone theirs) (replaceEntries {key = name} {value = FiberAt name key value world error} @{ne} right (hostOpened theirs) e)

    0 exact : runtimeSnapshot {name} {key} {world} {error} {value} (MkSystemState {name} {key} {world} {error} {value} ambient leftRight) =
      runtimeSnapshot {name} {key} {world} {error} {value} (MkSystemState {name} {key} {world} {error} {value} ambient rightLeft)
    exact = trans (doubleReplaceSnapshot ne right (hostOpened theirs) (hostDone theirs) ambient leftOnly)
      (trans (cong (\e => MkRuntimeSnapshot ambient (entriesRight e))
        (cong snapshotBindings (doubleReplaceSnapshot ne left (hostOpened ours) (hostDone ours) ambient cells)))
      (trans (cong (MkRuntimeSnapshot ambient) (sym (doubleWritesCrossing ne left right apart
        (hostOpened ours) (hostDone ours) (hostOpened theirs) (hostDone theirs) (bindings cells))))
      (trans (cong (\e => MkRuntimeSnapshot ambient (entriesLeft e))
        (sym (cong snapshotBindings (doubleReplaceSnapshot ne right (hostOpened theirs) (hostDone theirs) ambient cells))))
      (sym (doubleReplaceSnapshot ne left (hostOpened ours) (hostDone ours) ambient rightOnly)))))

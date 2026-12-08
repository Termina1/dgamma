module DGamma.L2R23TwoDelayMeasure

import Builtin
import Prelude.Basics
import Prelude.EqOrd
import Prelude.Interfaces
import Prelude.Types
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP3
import DGamma.CP5AvailabilityAwarePlacement
import DGamma.L2R5RootCatalog
import DGamma.L2R6Anchors
import DGamma.L2R6ForcedScan
import DGamma.L2R6Iteration
import DGamma.L2R20RetireScans
import DGamma.L2R20RetireSpine
import DGamma.L2R22ArbitraryGroup
import DGamma.L2R22GroupMeasure
import DGamma.L2R22SelectedObservations
import DGamma.L2R23GroupRanks
import DGamma.L2R23TwoDelay
import Data.List
import Data.List.Elem
import Data.Maybe
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

||| Native absolute ordinals compose across the actual checked chain, not
||| a separately evaluated trail reifier. The left length is physical.
export
0 chainCatalogAppend : {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, cut, last : SystemState name key value world error} -> (offset : Nat) ->
  (front : Transitions first cut) -> (tail : Transitions cut last) ->
  checkedChainCatalog offset (appendTransitions front tail) =
    checkedChainCatalog offset front ++ checkedChainCatalog (transitionCount front + offset) tail
chainCatalogAppend offset NoTransitions tail = Refl
chainCatalogAppend {name} {key} {world} {error} {value}
  offset (MoreTransitions (Fired ne ke a tag check) rest) tail =
  trans (cong (rootCatalogStep offset a) (chainCatalogAppend (S offset) rest tail))
    (trans (rootAppend a (checkedChainCatalog (S offset) rest) (checkedChainCatalog (transitionCount rest + S offset) tail))
      (cong (\start => rootCatalogStep offset a (checkedChainCatalog (S offset) rest) ++ checkedChainCatalog start tail)
        (sym (plusSuccRightSucc (transitionCount rest) offset))))
  where
    0 rootAppend : (action : Action name key value world error) ->
      (left, right : List (RootCatalogEntry name key world error value)) ->
      rootCatalogStep offset action (left ++ right) = rootCatalogStep offset action left ++ right
    rootAppend (OInsert who Root comp) left right = Refl
    rootAppend (OInsert who (ChildOf parent) comp) left right = Refl
    rootAppend (ORetire who) left right = Refl
    rootAppend (ORemove who) left right = Refl
    rootAppend (LBegin who) left right = Refl
    rootAppend (LAdvance who) left right = Refl
    rootAppend (LDivert who) left right = Refl
    rootAppend (LUnload who) left right = Refl
    rootAppend (LLeave who) left right = Refl

||| A native retirement gap consumes physical slots but contributes no
||| root identity to the compiled catalog.
export
0 chainRetireGap : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {root, owner : name} -> {n : Nat} ->
  {first, cut : SystemState name key value world error} -> {trace : Transitions first cut} ->
  (comp : Component key value world error) -> (offset : Nat) -> (run : RetireSpine ne ke root owner n trace) ->
  (transitionCount trace = n, checkedChainCatalog offset trace = [])
chainRetireGap {ne} {ke} comp offset run =
  case retireSpineScans ne ke comp offset 0 run of
    (count, catalog, _) => (count, trans (sym (catalogFromExactChain offset (retireSpineTrail run))) catalog)

||| Positional rule for a native delayed birth, with the original component
||| and the live native continuation. Only the exact checked gap can supply n.
export
0 chainGapThenRoot : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {root, owner : name} -> {n : Nat} ->
  {first, cut, born, last : SystemState name key value world error} -> {gapTrace : Transitions first cut} ->
  (comp : Component key value world error) -> (offset : Nat) -> (gap : RetireSpine ne ke root owner n gapTrace) ->
  (0 checked : checkedApplyAction @{ne} @{ke} (OInsert root Root comp) cut = Just (OInsertTag, born)) ->
  (rest : Transitions born last) ->
  checkedChainCatalog offset (appendTransitions gapTrace (MoreTransitions
    (Fired ne ke (OInsert root Root comp) OInsertTag checked) rest)) =
  MkRootCatalogEntry (n + offset) root comp :: checkedChainCatalog (S (n + offset)) rest
chainGapThenRoot {ne} {ke} {root} {gapTrace} comp offset gap checked rest =
  case chainRetireGap comp offset gap of
    (count, empty) => trans (chainCatalogAppend offset gapTrace (MoreTransitions
      (Fired ne ke (OInsert root Root comp) OInsertTag checked) rest))
      (rewrite empty in rewrite count in Refl)

module DGamma.L2R63NoSeedNoAttachment

import Data.DPair
import Data.List
import Data.List.Elem
import Decidable.Equality
import DGamma.Coeffects
import DGamma.Calculus
import DGamma.Metatheory
import DGamma.CP3
import DGamma.L2R23ChainWord
import DGamma.L2R63AttachedBundleSeed
import DGamma.L2R63LocatedActionInWord
import DGamma.L2R63AttachedWordContainsBundle

%default total
%unbound_implicits off

||| Authentic attachment is impossible on a native tape without a
||| key-bearing root birth. This uses the production empty-bundle history
||| and the actual decompositions, not a computed phase heuristic.
export
0 noSeedNoAttachment : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {initial, final : SystemState name key value world error} ->
  {tape : Transitions initial final} -> {label : Action name key value world error} -> {at : Nat} ->
  (0 noSeed : (root : name) -> (component : Component key value world error) -> (wanted : key) ->
    Elem (OInsert root Root component) (chainWord tape) -> Elem wanted (dependencies (componentProvisions component)) -> Void) ->
  Not (AttachedBundleOccurrence name key world error value ne ke tape label at)
noSeedNoAttachment {name} {key} {world} {error} {value} {ne} {tape} {label} noSeed attachment =
  reject (memberBundle attachment) (bundleOccurrence attachment) (memberForced attachment)
    (attachedWordContainsBundle attachment)
  where
    0 reject : {0 before, after : SystemState name key value world error} ->
      (bundle : Transitions before after) -> (loc : LocatedActionOccurrence label bundle) ->
      (0 forced : OrderedForcedRootBundle ne (bundleActor attachment) (memberCore attachment) [] bundle) ->
      (0 lift : (a : Action name key value world error) -> (0 inBundle : Elem a (chainWord bundle)) -> Elem a (chainWord tape)) -> Void
    reject NoTransitions loc forced lift = absurd (locatedActionInWord loc)
    reject (MoreTransitions (Fired cn ck a tag check) tail) loc forced lift =
      case attachedBundleSeed (Fired cn ck a tag check) tail forced of
        (root ** component ** wanted ** (same, declared)) => noSeed root component wanted
          (lift (OInsert root Root component) (replace {p = \selected => Elem selected (chainWord
            (MoreTransitions (Fired cn ck a tag check) tail))} same Here)) declared

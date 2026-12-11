module DGamma.L2R41ReleaseInterpreter

import Builtin
import Prelude.Basics
import Prelude.Types
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP3
import DGamma.CP4RuntimeBindings
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.L2R30LeafFrames
import DGamma.L2R30ReleaseRoutes
import DGamma.L2R30ReleaseBraid
import DGamma.L2R41ReleaseRoster
import DGamma.L2R41ReleaseScript
import Data.DPair
import Data.List
import Data.List.Elem
import Decidable.Equality

%default total
%unbound_implicits off

||| Chronological composition of genuine R30 braids. The middle index is
||| the exact returned physical path, not just its word or final snapshot.
||| Under carries the literal common native edge (not a synthetic match).
public export
data ReleaseBraidChain : {name, key, world, error : Type} -> {value : key -> Type} ->
  DecEq name -> {0 initial, leftEnd, rightEnd : SystemState name key value world error} ->
  Transitions initial leftEnd -> Transitions initial rightEnd -> Type where
  KeepRoute : {name, key, world, error : Type} -> {value : key -> Type} ->
    {ne : DecEq name} -> {0 initial, end : SystemState name key value world error} ->
    (run : Transitions initial end) -> ReleaseBraidChain {name} {key} {world} {error} {value} ne run run
  BraidMove : {name, key, world, error : Type} -> {value : key -> Type} ->
    {ne : DecEq name} -> {0 initial, leftEnd, rightEnd : SystemState name key value world error} ->
    {left : Transitions initial leftEnd} -> {right : Transitions initial rightEnd} ->
    (hops : Nat) -> ReleaseBraid {name} {key} {world} {error} {value} ne hops left right ->
    ReleaseBraidChain {name} {key} {world} {error} {value} ne left right
  BraidBelow : {name, key, world, error : Type} -> {value : key -> Type} ->
    {ne : DecEq name} -> {0 initial, cut, leftEnd, rightEnd : SystemState name key value world error} ->
    {left : Transitions cut leftEnd} -> {right : Transitions cut rightEnd} ->
    (head : Transition initial cut) -> ReleaseBraidChain {name} {key} {world} {error} {value} ne left right ->
    ReleaseBraidChain {name} {key} {world} {error} {value} ne (MoreTransitions head left) (MoreTransitions head right)
  ChainMoves : {name, key, world, error : Type} -> {value : key -> Type} ->
    {ne : DecEq name} -> {0 initial, leftEnd, midEnd, rightEnd : SystemState name key value world error} ->
    {left : Transitions initial leftEnd} -> {middle : Transitions initial midEnd} -> {right : Transitions initial rightEnd} ->
    ReleaseBraidChain {name} {key} {world} {error} {value} ne left middle ->
    ReleaseBraidChain {name} {key} {world} {error} {value} ne middle right ->
    ReleaseBraidChain {name} {key} {world} {error} {value} ne left right

||| Produced route and readiness at the same original cut. The root suffix
||| shares its exact ordered (name, component) index with the input.
public export
record ReleaseReordering {name, key, world, error : Type} {value : key -> Type}
  (ne : DecEq name) (ke : DecEq key) (owner : name)
  {ambient : world} {source : Registry name key value world error}
  {before : List name} (after : List name) {roots : List (name, Component key value world error)}
  {oldEnd : SystemState name key value world error}
  (0 original : ReleaseRoute {name} {key} {world} {error} {value} ne ke ambient source before roots oldEnd) where
  constructor MkReleaseReordering
  destination : SystemState name key value world error
  reorderedRoute : ReleaseRoute {name} {key} {world} {error} {value} ne ke ambient source after roots destination
  reorderedRoster : LeafRoster {name} {key} {world} {error} {value} ne owner source after
  0 actualBraidChain : ReleaseBraidChain {name} {key} {world} {error} {value} ne
    (releaseRouteTrace original) (releaseRouteTrace reorderedRoute)

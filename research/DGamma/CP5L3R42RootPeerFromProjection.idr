module DGamma.CP5L3R42RootPeerFromProjection

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP5L3R42ProjectedRootLookup
import DGamma.CP5L3R42RootCellFields
import DGamma.CP5L3R42RootProjection
import Decidable.Equality

%default total
%unbound_implicits off

||| Equality of the actual per-key projections transports a known root in
||| either direction, without assuming that the peer is already present.
public export
0 l3r42RootPeerFromProjection :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (source, peerState : SystemState name key value world error) -> (actor : name) ->
  (cell : Fiber name key value world error) ->
  lookupFiber {name} {key} {value} {world} {error} @{nameEq} actor (registry source) = Just cell -> fiberParent cell = Root ->
  l3r42RootProjection (lookupFiber {name} {key} {value} {world} {error} @{nameEq} actor (registry peerState)) =
  l3r42RootProjection (lookupFiber {name} {key} {value} {world} {error} @{nameEq} actor (registry source)) ->
  (peer : Fiber name key value world error **
    (lookupFiber {name} {key} {value} {world} {error} @{nameEq} actor (registry peerState) = Just peer,
     fiberParent peer = Root, fiberComponent peer = fiberComponent cell, retired peer = retired cell))
l3r42RootPeerFromProjection nameEq source peerState actor cell found root agreement =
  l3r42ProjectedRootLookup nameEq peerState actor (fiberComponent cell) (retired cell)
    (trans agreement (trans (cong l3r42RootProjection found)
      (cong (\parent => l3r42RootCellFields parent (fiberComponent cell) (retired cell)) root)))
